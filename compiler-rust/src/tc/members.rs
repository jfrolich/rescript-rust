//! The choice of a constructor or a label (CHECKER_REWRITE.md 10.22, decisions
//! 96 to 98): which declaration the expected type belongs to, when two types
//! are one, the member a name stands for, and the members of the types of
//! other units, translated one at a time. (R5b-2)

use super::aliased::OwnType;
use super::decl::{
    Decls, DeprecatedException, EXN, MEMBER_ARGS_SHIFT, MEMBER_FIELDS, MEMBER_INLINE,
    MEMBER_MUTABLE, MEMBER_OPTIONAL, MEMBER_RENAMED, MEMBER_WARNS, MemberRow, NOT_LOCAL, OPEN,
    RECORD, STATED, VARIANT,
};
use super::expand::{ALIAS, DATATYPE, ExpandMode, TypeTable};
use super::foreign::{ForeignException, Named};
use super::graph::{CONSTR, Graph, NONE, Ty};
use super::name_table::Name;
use super::names::{ModuleShape, PathError, PathErrorKind, TypeTarget};
use super::pattern::FIELD_OPTIONAL;
use super::scope::{
    Binder, BinderKind, Candidates, Found, Key, Namespace, POSITIVE, Resolved, ResolvedKind,
    Scopes, TableId, UNIT_MASK, WarningKind,
};
use super::segment::{
    ConstructorArgumentsRow, DECL_PRIVATE, DECL_UNBOXED, DeclarationKind, EXTENSION_PAYLOAD,
    Segment,
};
use super::template::RELATIVE;
use super::unify::Checker;
use super::walk::typetexp::{Annot, AnnotState};
use super::walk::{ErrorKind, Walker};
use super::{Declined, Stop};
use crate::parse_arena::LidentIdx;
use crate::parser::ast::Loc;
use crate::parser::longident::Longident;

/// What `extract_concrete_typedecl` answers (compiler/ml/ctype.ml:1290-1302):
/// 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Concrete {
    /// The type as it is written, a type index: what an error names.
    pub written: u32,
    /// The first type of its expansions that is a record, a variant or open.
    pub declaration: u32,
}

/// The members of a type: 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Run {
    /// Its first row in `Decls::members`; the row of the member at a position
    /// is that many after it.
    pub first: u32,
    pub len: u32,
    /// For a type of another unit its row in `ForeignTypes::rows`, else
    /// [`NONE`].
    pub row: u32,
    /// `decl::{RECORD, VARIANT, OPEN}`, or [`NOT_LOCAL`] for a type without
    /// members.
    pub kind: u8,
    /// `type_private = Private`.
    pub private: bool,
    /// `Record_unboxed`.
    pub unboxed: bool,
}

/// The constructor a written name stands for: 12 bytes. (R5b-6)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Chosen {
    pub owner: u32,
    pub position: u32,
    /// Its binder when this unit declares it or it is predefined, else
    /// [`NONE`]: where its use is marked.
    binder: u32,
}

impl Run {
    /// The row of the member at `position` in `Decls::members`. O(1).
    fn at(self, position: u32) -> u32 {
        assert!(self.has(position), "a member of the type");
        self.first + position
    }

    /// Whether the type has a member at `position`. O(1). A type without members has
    /// none: its `first` is no row to count from. The exceptions are not one run,
    /// so `exn` has no length, and it counts from row 0.
    fn has(self, position: u32) -> bool {
        position < self.len || self.kind == OPEN
    }
}

const NO_RUN: Run = Run {
    first: NONE,
    len: 0,
    row: NONE,
    kind: NOT_LOCAL,
    private: false,
    unboxed: false,
};

/// The row of a member of another unit that no use has filled. Its name says
/// so.
pub const UNFILLED: MemberRow = MemberRow {
    name: Name(NONE),
    result: Ty(NONE),
    types: 0,
    flags: 0,
};

/// The members of a type by name: a run of pairs (name, position), sorted. 16
/// bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
struct Index {
    /// [`NONE`] when no use has asked for it.
    start: u32,
    len: u32,
    labels: Labels,
}

/// What a record expression asks of all the labels of its type: 8 bytes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub struct Labels {
    /// How many are not optional.
    pub mandatory: u32,
    /// One is mutable.
    pub mutable: bool,
}

impl Labels {
    /// O(1).
    fn add(&mut self, optional: bool, mutable: bool) {
        self.mandatory += u32::from(!optional);
        self.mutable |= mutable;
    }
}

const NO_INDEX: Index = Index {
    start: NONE,
    len: 0,
    labels: Labels {
        mandatory: 0,
        mutable: false,
    },
};

/// Up to this many members of a type of the unit are looked through one by one.
const SCANNED: u32 = 8;

/// Whether a candidate type fits the labels of a record
/// (`disambiguate_label_by_ids`, compiler/ml/typecore.ml:1097-1130).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
enum Fit {
    /// A label is not one of its.
    No,
    /// It has them all; in an expression some mandatory one is not written.
    Labels,
    Whole,
}

/// The tables of the choice of members, a part of `Decls`.
#[derive(Default)]
pub struct Members {
    /// By type index: the binder of a type of the unit or a predefined one, and
    /// the binder of its first member, which the others follow.
    pub binders: Vec<[u32; 2]>,
    /// By type index: the run of a type of another unit, once one of its
    /// members was asked for.
    pub(super) runs: Vec<Run>,
    /// By type index: the index of a type of the unit, in `names`.
    indexes: Vec<Index>,
    names: Vec<[u32; 2]>,
    /// By `ForeignTypes::slot_of`: the index of a declaration of another unit,
    /// in `foreign_names`. Both are kept for the worker: the names are interned
    /// once a worker, as `Scopes::import_table` does.
    foreign_indexes: Vec<Index>,
    foreign_names: Vec<[u32; 2]>,
    /// By type index: `generation << 2 | Fit` of the last record it was judged
    /// for.
    judged: Vec<u32>,
    judgement: u32,
    /// Scratch of warning 41: the candidates of one name.
    candidates: Vec<Found>,
    /// The labels of the last record chosen, in the order written.
    pub chosen: Vec<u32>,
    /// Scratch of `Walker::sort_labels`: a position and an index in `chosen`.
    pub order: Vec<[u32; 2]>,
    /// The instances of a member's types: scratch of the walk.
    pub copies: Vec<Ty>,
    /// The labels of the record being chosen: names, and paths with places.
    written: Vec<Name>,
    written_at: Vec<Loc<LidentIdx>>,
    /// What rows of `WarningKind::AmbiguousName` say: a count and the names, a
    /// count and the type indices, and 1 when it is one warning for a record.
    pub ambiguous: Vec<u32>,
    /// By type index: that a type of the unit repeats this one, the end of its chain
    /// ([`TypeTable::end_of`]). Empty while none does. (R6f)
    repeated: Vec<bool>,
}

impl Members {
    /// The length of every pool but the marks and the scratch.
    #[cfg(test)]
    pub fn lengths(&self) -> [usize; 8] {
        [
            self.binders.len(),
            self.runs.len(),
            self.indexes.len(),
            self.names.len(),
            self.foreign_indexes.len(),
            self.foreign_names.len(),
            self.judged.len(),
            self.ambiguous.len(),
        ]
    }

    /// Forget the unit; `first` is the number of predefined types. O(1) a pool.
    /// The pattern names every field.
    pub fn reset(&mut self, first: u32) {
        let Members {
            binders,
            runs,
            indexes,
            names,
            foreign_indexes: _,
            foreign_names: _,
            judged,
            judgement,
            candidates,
            chosen,
            order,
            copies,
            written,
            written_at,
            ambiguous,
            repeated,
        } = self;
        binders.truncate(first as usize);
        runs.clear();
        indexes.clear();
        names.clear();
        judged.clear();
        *judgement = 0;
        candidates.clear();
        chosen.clear();
        order.clear();
        copies.clear();
        written.clear();
        written_at.clear();
        ambiguous.clear();
        repeated.clear();
    }

    /// A type of the unit repeats the members of `end`. Amortized O(1).
    pub fn repeat(&mut self, end: u32) {
        let at = end as usize;
        if at >= self.repeated.len() {
            self.repeated.resize(at + 1, false);
        }
        self.repeated[at] = true;
    }

    /// The binders of a type of this worker's own tables. Amortized O(1).
    pub fn bound(&mut self, type_index: u32, binder: Binder, members: u32) {
        let at = type_index as usize;
        if at >= self.binders.len() {
            self.binders.resize(at + 1, [NONE; 2]);
        }
        self.binders[at] = [binder.0, members];
    }
}

/// The position of `name` in a sorted index. 1 step a comparison, at most
/// log2 of the members and one.
fn search(pairs: &[[u32; 2]], name: Name) -> Option<u32> {
    let (mut low, mut high) = (0, pairs.len());
    while low < high {
        #[cfg(test)]
        super::steps::tick();
        let middle = low + (high - low) / 2;
        match pairs[middle][0].cmp(&name.0) {
            std::cmp::Ordering::Equal => return Some(pairs[middle][1]),
            std::cmp::Ordering::Less => low = middle + 1,
            std::cmp::Ordering::Greater => high = middle,
        }
    }
    None
}

impl TypeTable {
    /// `expand_path` (compiler/ml/typecore.ml:810-819): the end of the chain of
    /// manifests of a type, through private ones and re-exports. It is
    /// `expand_head` too of a type with members, which goes through a private
    /// one of those (`find_type_expansion`, compiler/ml/env.ml:1036). Two types
    /// are one for the choice of a member when their ends are
    /// (`compare_type_path`, 821). Not while a group is open: its manifests are
    /// not captured yet.
    ///
    /// 1 step a manifest of the chain. No write, no instance.
    pub fn end_of(&self, g: &mut Graph, mut type_index: u32) -> u32 {
        debug_assert!(!self.open_group);
        loop {
            #[cfg(test)]
            super::steps::tick();
            let info = self.info(type_index);
            if info.flags & ALIAS != 0 {
                type_index = info.manifest;
                continue;
            }
            if info.manifest == NONE {
                return type_index;
            }
            let manifest = self.manifests[info.manifest as usize];
            let body = manifest.body.0;
            let node = if body & RELATIVE != 0 {
                g.template_nodes[(manifest.template.nodes + (body & !RELATIVE)) as usize]
            } else {
                let body = g.repr(Ty(body));
                g.nodes[body.0 as usize]
            };
            if node.tag() != CONSTR {
                return type_index;
            }
            type_index = node.a;
        }
    }
}

impl Decls {
    /// The members of a type. O(1); the first time for a type of another unit
    /// one binary search of the unit's foreign types and a fill of 16 bytes a
    /// member, no step a member.
    pub fn members_of(&mut self, annot: &Annot<'_>, owner: u32) -> Run {
        if self.row_of(owner).kind != NOT_LOCAL {
            return self.known_members(owner);
        }
        let at = owner as usize;
        if let Some(&run) = self.uses.runs.get(at)
            && run.first != NONE
        {
            return run;
        }
        let rows = &annot.st.foreign.rows;
        let Ok(row) = rows.binary_search_by_key(&owner, |row| row.type_index) else {
            return match annot.st.foreign.own.row(owner) {
                Some(own) => self.run_through(own),
                None => NO_RUN,
            };
        };
        let named = rows[row];
        let segment = &*annot.scopes.units[named.unit as usize].segment;
        let declared = segment.type_declarations[named.declaration as usize];
        let first = self.members.len() as u32;
        let len = declared.member_len;
        self.members.resize((first + len) as usize, UNFILLED);
        let run = Run {
            first,
            len,
            row: row as u32,
            kind: match declared.kind {
                DeclarationKind::Abstract => NOT_LOCAL,
                DeclarationKind::Record => RECORD,
                DeclarationKind::Variant => VARIANT,
                DeclarationKind::Open => OPEN,
            },
            private: declared.flags & DECL_PRIVATE != 0,
            unboxed: declared.flags & DECL_UNBOXED != 0,
        };
        self.set_run(owner, run);
        run
    }

    /// Amortized O(1).
    fn set_run(&mut self, owner: u32, run: Run) {
        let (runs, at) = (&mut self.uses.runs, owner as usize);
        if at >= runs.len() {
            runs.resize(at + 1, NO_RUN);
        }
        runs[at] = run;
    }

    /// The members of a type of this unit under an alias: a copy of the declared rows,
    /// 16 bytes a member and no step, whose types wait for a use ([`Decls::member_at`]).
    /// Their result says so: it is [`NONE`].
    #[cold]
    fn run_through(&mut self, own: OwnType) -> Run {
        let of = self.known_members(own.declared);
        let run = Run {
            first: self.members.len() as u32,
            ..of
        };
        let members = of.first as usize..(of.first + of.len) as usize;
        self.members.extend_from_within(members);
        for member in &mut self.members[run.first as usize..] {
            member.result = Ty(NONE);
        }
        self.set_run(own.type_index, run);
        run
    }

    /// `new` is the row under an alias of the exception `member`: what is said of the use
    /// of a deprecated one is said of it. One binary search when it is.
    fn same_exception(&mut self, member: u32, new: u32, instance: u32) {
        self.aliased_exceptions.push([new, member, instance]);
        self.extensions.push(new);
        if self.members[member as usize].flags & MEMBER_WARNS == 0 {
            return;
        }
        let rows = &mut self.deprecated_exceptions;
        let at = rows.binary_search_by_key(&member, |row| row.member);
        let row = rows[at.expect("`MEMBER_WARNS`")].clone();
        rows.push(DeprecatedException { member: new, ..row });
    }

    /// The types of the member `at`, at `position` of a type under an alias, are written:
    /// those of the declared one, renamed. 1 step a parameter and an argument, and
    /// `ForeignTypes::own_member`.
    fn fill_through(
        &mut self,
        annot: &mut Annot<'_>,
        owner: u32,
        position: u32,
        at: u32,
    ) -> Result<(), Stop> {
        let AnnotState {
            declared, foreign, ..
        } = &mut *annot.st;
        let own = foreign.own.row(owner).expect("a type under an alias");
        let from = self.known_members(own.declared).at(position);
        let member = self.members[from as usize];
        if member.flags & MEMBER_INLINE != 0 {
            return self.lift_through(annot, own.instance, from, at);
        }
        let end = member
            .stated()
            .map_or(member.types().end, |stated| stated + 1);
        let mut roots = vec![member.result];
        roots.extend_from_slice(&self.types[member.types().start..end]);
        let mut types = Vec::with_capacity(roots.len());
        foreign
            .own_member(
                annot.c,
                declared,
                annot.scopes,
                annot.units,
                own.instance,
                &roots,
                &mut types,
            )
            .map_err(Stop::Declined)?;
        self.members[at as usize] = MemberRow {
            result: types[0],
            types: self.types.len() as u32,
            ..member
        };
        self.types.extend_from_slice(&types[1..]);
        Ok(())
    }

    /// The constructor or exception `at`, read from the module `instance`, gets the inline
    /// record of `from`, the declared one: a type of its own whose fields have the types
    /// the alias names. 1 step a field, `ForeignTypes::own_member` and [`Decls::lift`].
    /// (R6e)
    fn lift_through(
        &mut self,
        annot: &mut Annot<'_>,
        instance: u32,
        from: u32,
        at: u32,
    ) -> Result<(), Stop> {
        let member = self.members[from as usize];
        let target = self.inline_type(&annot.c.g, from);
        let private = self.rows[target as usize].flags & super::decl::PRIVATE != 0;
        let unboxed = self.representation(target).is_some();
        let fields = self.declared_types(&annot.c.g, from).0;
        let mut roots = vec![member.result];
        roots.extend_from_slice(&self.types[fields.clone()]);
        roots.extend(member.stated().map(|at| self.types[at]));
        let mut types = Vec::with_capacity(roots.len());
        let AnnotState {
            declared, foreign, ..
        } = &mut *annot.st;
        foreign
            .own_member(
                annot.c,
                declared,
                annot.scopes,
                annot.units,
                instance,
                &roots,
                &mut types,
            )
            .map_err(Stop::Declined)?;
        let (copies, first) = self.copied_fields(annot, from, None);
        self.types.truncate(copies.start);
        self.types.extend_from_slice(&types[1..]);
        let kept = member.flags & ((1 << MEMBER_ARGS_SHIFT) - 1) & !MEMBER_INLINE;
        // An exception is known by the node of its result ([`Decls::is_extension`]).
        let result = if self.is_extension(from) {
            member.result
        } else {
            types[0]
        };
        self.members[at as usize] = MemberRow {
            result,
            types: copies.start as u32,
            flags: kept | MEMBER_FIELDS | (fields.len() as u32) << MEMBER_ARGS_SHIFT,
            ..member
        };
        self.lift(annot, at, first, [private, unboxed], Some(target));
        Ok(())
    }

    /// [`Decls::members_of`] of a type that a member in use belongs to. O(1).
    pub fn known_members(&self, owner: u32) -> Run {
        let row = self.row_of(owner);
        if row.kind == NOT_LOCAL {
            return self.uses.runs[owner as usize];
        }
        Run {
            first: row.members,
            len: row.member_len,
            row: NONE,
            kind: row.kind,
            private: row.flags & super::decl::PRIVATE != 0,
            unboxed: row.kind == RECORD && row.flags & STATED != 0,
        }
    }

    /// The member of type `owner` at `position`, its row filled. O(1); the
    /// first time for a member of another unit `ForeignTypes::member`, or
    /// `ForeignTypes::exception_member`.
    pub fn member_at(
        &mut self,
        annot: &mut Annot<'_>,
        owner: u32,
        position: u32,
    ) -> Result<u32, Stop> {
        let run = self.members_of(annot, owner);
        let at = run.at(position);
        if self.members[at as usize].name.0 == NONE {
            if run.kind == OPEN {
                self.fill_exception(annot, at)?;
                return Ok(at);
            }
            let AnnotState {
                declared, foreign, ..
            } = &mut *annot.st;
            let row = foreign.rows[run.row as usize];
            let types = &mut self.types;
            let filled = foreign
                .member(
                    annot.c,
                    declared,
                    annot.scopes,
                    annot.units,
                    row,
                    position,
                    types,
                )
                .map_err(Stop::Declined)?;
            self.members[at as usize] = filled;
            if filled.flags & MEMBER_FIELDS != 0 {
                let segment = &annot.scopes.units[row.unit as usize].segment;
                let declared = segment.type_declarations[row.declaration as usize];
                let constructor = segment.members[(declared.members + position) as usize].args;
                let constructor = segment.signature.constructors[constructor as usize];
                let published = [row.unit, constructor.arguments];
                let info = annot.c.types.info(owner);
                let target = match info.flags & ALIAS {
                    0 => None,
                    _ => {
                        let member = self.member_at(annot, info.manifest, position)?;
                        Some(self.inline_type(&annot.c.g, member))
                    }
                };
                self.inline_labels(annot, at, published, [run.private, run.unboxed], target);
            }
        } else if self.members[at as usize].result.0 == NONE {
            self.fill_through(annot, owner, position, at)?;
        }
        Ok(at)
    }

    /// The inline record of the constructor `member` of another unit, a type of this
    /// one: its labels are those of the row `arguments` of the unit `unit`
    /// ([`Decls::lift`]). One `NameTable::intern` a label, two for one with `@as`. (R6e)
    fn inline_labels(
        &mut self,
        annot: &mut Annot<'_>,
        member: u32,
        [unit, arguments]: [u32; 2],
        facts: [bool; 2],
        target: Option<u32>,
    ) {
        let Scopes { names, units, .. } = &mut *annot.scopes;
        let segment = &*units[unit as usize].segment;
        let pools = &segment.signature;
        let ConstructorArgumentsRow::Record(labels) =
            pools.constructor_arguments[arguments as usize]
        else {
            unreachable!("the types of fields");
        };
        let first = self.members.len() as u32;
        for label in &pools.labels[labels.start as usize..(labels.start + labels.len) as usize] {
            let name = pools.identifiers[label.ident as usize].name;
            let mutable = if label.mutable { MEMBER_MUTABLE } else { 0 };
            let optional = if label.optional { MEMBER_OPTIONAL } else { 0 };
            let mut flags = mutable | optional | 1 << MEMBER_ARGS_SHIFT;
            if label.runtime_name != NONE {
                let runtime = names.intern(segment.text(label.runtime_name));
                self.renamed.push((self.members.len() as u32, runtime));
                flags |= MEMBER_RENAMED;
            }
            // `Decls::lift` writes the types.
            self.members.push(MemberRow {
                name: names.intern(segment.text(name)),
                flags,
                ..UNFILLED
            });
        }
        self.lift(annot, member, first, facts, target);
    }

    /// The row of an exception of another unit, `at`, which so far names its place
    /// in `ForeignTypes::exceptions`, is written: `ForeignTypes::exception_member`.
    fn fill_exception(&mut self, annot: &mut Annot<'_>, at: u32) -> Result<(), Stop> {
        let AnnotState {
            declared, foreign, ..
        } = &mut *annot.st;
        let row = self.members[at as usize];
        let exception = foreign.exceptions[row.types as usize];
        let types = &mut self.types;
        let (name, types, flags) = foreign
            .exception_member(
                annot.c,
                declared,
                annot.scopes,
                annot.units,
                exception,
                row.flags,
                types,
            )
            .map_err(Stop::Declined)?;
        self.members[at as usize] = MemberRow {
            name,
            types,
            flags,
            ..row
        };
        if flags & MEMBER_FIELDS != 0 {
            let segment = &annot.scopes.units[exception.unit as usize].segment;
            let arguments = segment.signature.extensions[exception.extension as usize].arguments;
            let target = match exception.instance {
                NONE => None,
                _ => {
                    let own = ForeignException {
                        instance: NONE,
                        ..exception
                    };
                    let member = self.exception_member(annot, own, row.flags);
                    self.member_at(annot, EXN, member)?;
                    Some(self.inline_type(&annot.c.g, member))
                }
            };
            let published = [exception.unit, arguments];
            self.inline_labels(annot, at, published, [false, false], target);
        }
        Ok(())
    }

    /// The row of an exception of another unit, which [`Decls::member_at`] fills;
    /// `name` is its text there. One hash.
    fn exception_member(
        &mut self,
        annot: &mut Annot<'_>,
        exception: ForeignException,
        name: u32,
    ) -> u32 {
        let foreign = &mut annot.st.foreign;
        let (row, new) = foreign.exception(exception, self.members.len() as u32);
        if new {
            self.members.push(MemberRow {
                result: Ty(self.exn),
                types: foreign.exceptions.len() as u32 - 1,
                flags: name,
                ..UNFILLED
            });
            self.extensions.push(row);
        }
        row
    }

    /// The type a member in use belongs to and its position there, as
    /// [`Walker::owner`], once the types are made. O(1): the result of a member is its
    /// declaration's own node, and a use has made the run of the type.
    pub fn place_of(&self, g: &Graph, member: u32) -> (u32, u32) {
        let node = g.nodes[self.members[member as usize].result.0 as usize];
        debug_assert_eq!(node.tag(), CONSTR);
        let row = self.row_of(node.a);
        let first = match row.kind {
            NOT_LOCAL => self.uses.runs[node.a as usize].first,
            _ => row.members,
        };
        (node.a, member - first)
    }
}

impl Checker {
    /// `extract_concrete_typedecl` of a type (compiler/ml/ctype.ml:1290-1302):
    /// expanded one step at a time until a declaration has members, so a
    /// re-export stops the walk and a private abbreviation gives `None`.
    ///
    /// 1 step a type of the chain, and `Checker::expand_once` for each that is
    /// an abbreviation.
    pub fn concrete(&mut self, ty: Ty) -> Option<Concrete> {
        let mut ty = self.g.repr(ty);
        let mut written = NONE;
        loop {
            #[cfg(test)]
            super::steps::tick();
            let node = self.g.nodes[ty.0 as usize];
            if node.tag() != CONSTR {
                return None;
            }
            if written == NONE {
                written = node.a;
            }
            if self.types.info(node.a).flags & DATATYPE != 0 {
                return Some(Concrete {
                    written,
                    declaration: node.a,
                });
            }
            // `Cannot_expand` is `Not_found` (1298).
            match self.expand_once(ty, ExpandMode::Safe) {
                Ok(next) if next.0 != NONE => ty = self.g.repr(next),
                Ok(_) | Err(_) => return None,
            }
        }
    }
}

impl<'a> Walker<'a> {
    /// [`Checker::concrete`].
    pub fn concrete(&mut self, ty: Ty) -> Option<Concrete> {
        self.annot.c.concrete(ty)
    }

    /// Whether two types are one for the choice of a member: the two chains of
    /// manifests.
    pub fn same_type(&mut self, left: u32, right: u32) -> bool {
        let c = &mut *self.annot.c;
        left == right || c.types.end_of(&mut c.g, left) == c.types.end_of(&mut c.g, right)
    }

    // ----- The members of a type, by position -----

    /// [`Decls::members_of`].
    pub fn members_of(&mut self, owner: u32) -> Run {
        self.decls.members_of(&self.annot, owner)
    }

    /// [`Decls::known_members`].
    pub fn known_members(&self, owner: u32) -> Run {
        self.decls.known_members(owner)
    }

    /// [`Decls::member_at`].
    pub fn member(&mut self, owner: u32, position: u32) -> Result<u32, Stop> {
        self.decls.member_at(&mut self.annot, owner, position)
    }

    /// The declaration of the type `run` is of, when that is of another unit. O(1).
    pub fn foreign_declaration(&self, run: Run) -> Option<(&Segment, u32)> {
        if run.row == NONE {
            return None;
        }
        let row = self.annot.st.foreign.rows[run.row as usize];
        let unit = &self.annot.scopes.units[row.unit as usize];
        Some((&*unit.segment, row.declaration))
    }

    /// `OwnTypes::declared`: what a type of the unit was declared as is asked of it.
    pub fn declared_type(&self, owner: u32) -> u32 {
        self.annot.st.foreign.own.declared(owner)
    }

    /// Whether a type is a variant declared `@unboxed`, whose members are known.
    /// O(1); of this unit [`Decls::layout`].
    pub fn is_untagged(&self, owner: u32) -> bool {
        let run = self.known_members(owner);
        run.kind == VARIANT
            && match self.foreign_declaration(run) {
                Some((segment, declaration)) => {
                    // `TypeDecl::flags` tells it of a type that is no variant only.
                    let details = segment.signature.type_details[declaration as usize];
                    segment.signature.layouts[details.representation as usize].unboxed
                }
                None => {
                    let layout = self.decls.layout(self.declared_type(owner));
                    layout.is_some_and(|layout| layout.unboxed)
                }
            }
    }

    /// The type a member belongs to, and its position there. O(1).
    pub fn owner(&mut self, member: u32) -> (u32, u32) {
        let result = self.decls.members[member as usize].result;
        let owner = self.node_of(result).a;
        let run = self.members_of(owner);
        let position = member.wrapping_sub(run.first);
        assert!(run.has(position), "a member of its result");
        (owner, position)
    }

    /// Which member of all it is: the type its declaration ends at
    /// ([`TypeTable::end_of`]) and the position there. Each spelling of a type
    /// (`M.t`, by an alias of `M`, a re-export) has a run of rows of its own, so
    /// two rows can be one member and are never compared by their numbers.
    /// O(manifests of the type).
    pub fn identity(&mut self, member: u32) -> (u32, u32) {
        let (owner, position) = self.owner(member);
        let c = &mut *self.annot.c;
        (c.types.end_of(&mut c.g, owner), position)
    }

    /// `lbl_pos`: which label of its record it is. It is [`Walker::identity`] for
    /// the labels of one expression or pattern once each was unified with its
    /// type, and all that OCaml compares (compiler/ml/typecore.ml:1233, 2440,
    /// 3155). O(1).
    pub fn label_position(&mut self, field: u32) -> u32 {
        self.owner(field & !FIELD_OPTIONAL).1
    }

    /// How many arguments the constructor of `owner` at `position` has, used or
    /// not. O(1).
    pub fn arity(&mut self, owner: u32, position: u32) -> u32 {
        let run = self.members_of(owner);
        self.arity_in(run, position)
    }

    /// [`Walker::arity`] of a member of `run`. O(1).
    pub fn arity_in(&self, run: Run, position: u32) -> u32 {
        let member = self.decls.members[run.at(position) as usize];
        if member.name.0 != NONE {
            return member.flags >> MEMBER_ARGS_SHIFT;
        }
        let row = self.annot.st.foreign.rows[run.row as usize];
        let segment = &*self.annot.scopes.units[row.unit as usize].segment;
        row.arity(segment, position)
    }

    /// The name of the member of `owner` at `position`, used or not. One
    /// `Scopes::segment_name` for one of another unit that is not.
    pub fn member_name(&mut self, owner: u32, position: u32) -> Name {
        let run = self.members_of(owner);
        let name = self.decls.members[run.at(position) as usize].name;
        if name.0 != NONE {
            return name;
        }
        let row = self.annot.st.foreign.rows[run.row as usize];
        let scopes = &mut *self.annot.scopes;
        let segment = &*scopes.units[row.unit as usize].segment;
        let declared = segment.type_declarations[row.declaration as usize];
        let member = segment.members[(declared.members + position) as usize];
        scopes.segment_name(row.unit, member.name)
    }

    // ----- By name -----

    /// The index by name of a type's members, made the first time: 1 step a
    /// member and a sort, once a unit for a type of the unit and once a WORKER
    /// for one of another, whose names are interned then.
    fn index(&mut self, owner: u32, run: Run) -> (Index, bool) {
        let uses = &mut self.decls.uses;
        let foreign = run.row != NONE;
        let slot = if foreign {
            let st = &*self.annot.st;
            st.foreign.slot_of(st.foreign.rows[run.row as usize])
        } else {
            owner as usize
        };
        let (indexes, pairs) = if foreign {
            (&mut uses.foreign_indexes, &mut uses.foreign_names)
        } else {
            (&mut uses.indexes, &mut uses.names)
        };
        if slot >= indexes.len() {
            indexes.resize(slot + 1, NO_INDEX);
        }
        if indexes[slot].start != NONE {
            return (indexes[slot], foreign);
        }
        let start = pairs.len();
        let mut labels = Labels::default();
        if foreign {
            let row = self.annot.st.foreign.rows[run.row as usize];
            let Scopes {
                names,
                units,
                segment_names,
                ..
            } = &mut *self.annot.scopes;
            let slot = &units[row.unit as usize];
            let segment = &*slot.segment;
            let first = segment.type_declarations[row.declaration as usize].members as usize;
            for (position, member) in segment.members[first..first + run.len as usize]
                .iter()
                .enumerate()
            {
                #[cfg(test)]
                super::steps::tick();
                let name = segment_names.name(names, slot, member.name);
                pairs.push([name.0, position as u32]);
                // Bits 0 and 1 of a label's flags (bridge/from_old.rs).
                labels.add(member.flags & 2 != 0, member.flags & 1 != 0);
            }
        } else {
            let members = run.first as usize..(run.first + run.len) as usize;
            for (position, member) in self.decls.members[members].iter().enumerate() {
                #[cfg(test)]
                super::steps::tick();
                pairs.push([member.name.0, position as u32]);
                labels.add(
                    member.flags & MEMBER_OPTIONAL != 0,
                    member.flags & MEMBER_MUTABLE != 0,
                );
            }
        }
        pairs[start..].sort_unstable();
        // Of two labels of one name, which a spread can give an inline record, the
        // first is found.
        for at in start + 1..pairs.len() {
            if pairs[at][0] == pairs[at - 1][0] {
                pairs[at][1] = pairs[at - 1][1];
            }
        }
        indexes[slot] = Index {
            start: start as u32,
            len: run.len,
            labels,
        };
        (indexes[slot], foreign)
    }

    /// The position of the member `name` of type `owner`. At most 8 steps for a
    /// small type of the unit, else [`Walker::index`] once and log2 of the
    /// members.
    pub(super) fn position(&mut self, owner: u32, name: Name) -> Option<u32> {
        let run = self.members_of(owner);
        if run.row == NONE && run.len <= SCANNED {
            let members = run.first as usize..(run.first + run.len) as usize;
            return self.decls.members[members]
                .iter()
                .position(|member| {
                    #[cfg(test)]
                    super::steps::tick();
                    member.name == name
                })
                .map(|position| position as u32);
        }
        let (index, foreign) = self.index(owner, run);
        let pairs = index.start as usize..(index.start + index.len) as usize;
        let uses = &self.decls.uses;
        search(
            if foreign {
                &uses.foreign_names[pairs]
            } else {
                &uses.names[pairs]
            },
            name,
        )
    }

    /// What all labels of the record `owner` are together. O(1) after
    /// [`Walker::index`], at most 8 loads for a small type of the unit.
    pub fn all_labels(&mut self, owner: u32) -> Labels {
        let run = self.members_of(owner);
        if run.row == NONE && run.len <= SCANNED {
            let members = run.first as usize..(run.first + run.len) as usize;
            let mut labels = Labels::default();
            for member in &self.decls.members[members] {
                labels.add(
                    member.flags & MEMBER_OPTIONAL != 0,
                    member.flags & MEMBER_MUTABLE != 0,
                );
            }
            return labels;
        }
        self.index(owner, run).0.labels
    }

    // ----- What a written name stands for -----

    /// The name of a member and, for a path, the module it is read from, whose
    /// modules are then used at `lid.loc` and stay in `AnnotState::modules`
    /// (`lookup_all_simple`, compiler/ml/env.ml:1165-1182). A module that is not
    /// there is an error.
    ///
    /// O(1), and for a path 1 step a component and `Scopes::lookup_path`.
    fn member_path(
        &mut self,
        lid: &Longident,
        qualifier: Option<&Longident>,
        loc: u32,
    ) -> Result<(Name, Option<TableId>), Stop> {
        let (prefix, last) = match lid {
            Longident::Lident(last) => (qualifier, *last),
            Longident::Ldot(prefix, last) => (Some(&**prefix), *last),
            Longident::Lapply(..) => return Err(Stop::Declined(Declined::FunctorApplication)),
        };
        let name = self.name(last);
        self.annot.st.modules.clear();
        let Some(mut rest) = prefix else {
            return Ok((name, None));
        };
        self.annot.st.path.clear();
        loop {
            #[cfg(test)]
            super::steps::tick();
            let (component, before) = match rest {
                Longident::Lident(text) => (*text, None),
                Longident::Ldot(before, text) => (*text, Some(&**before)),
                Longident::Lapply(..) => return Err(Stop::Declined(Declined::FunctorApplication)),
            };
            let component = self.name(component);
            self.annot.st.path.push(component);
            match before {
                Some(before) => rest = before,
                None => break,
            }
        }
        let annot = &mut self.annot;
        let AnnotState { path, modules, .. } = &mut *annot.st;
        path.reverse();
        let shape = annot
            .scopes
            .lookup_path(Namespace::Module, path, modules, annot.units)
            .and_then(|found| {
                modules.push(found);
                annot.scopes.module_shape(found.item, annot.units)
            });
        match shape {
            Ok(ModuleShape::Structure(table)) => {
                annot.scopes.use_modules(modules, path, loc);
                Ok((name, Some(table)))
            }
            Ok(ModuleShape::Abstract(_)) => Err(Stop::Declined(Declined::AbstractModule)),
            Ok(ModuleShape::Functor) => {
                let error = PathError {
                    kind: PathErrorKind::Functor,
                    component: (path.len() - 1).min(u16::MAX as usize) as u16,
                };
                Err(self.refuse(ErrorKind::UnboundModule, loc, error.word()))
            }
            Err(error) => Err(match error.kind {
                PathErrorKind::Abstract
                | PathErrorKind::Application
                | PathErrorKind::Unsupported => {
                    Stop::Declined(super::foreign::declined(error.kind))
                }
                PathErrorKind::Unbound
                | PathErrorKind::UnboundModule
                | PathErrorKind::Functor
                | PathErrorKind::MissingAlias
                | PathErrorKind::RecursiveModule => {
                    self.refuse(ErrorKind::UnboundModule, loc, error.word())
                }
            }),
        }
    }

    /// The type and the position of what a candidate names, the type entered
    /// in the unit with the spelling it is reached by: a member read through a
    /// module alias belongs to the alias's type (`Mid.B.A` is a `Mid.B.t`). An
    /// exception is a member of `exn` at the position of its row; that of one of
    /// another unit is filled when it is chosen, by [`Walker::member`]. (R5b-6)
    ///
    /// O(1) for a member of the unit, else a binary search of the unit's
    /// declarations, `ForeignTypes::module_instance` and
    /// `ForeignTypes::enter`.
    pub(super) fn resolve(&mut self, found: Found) -> Result<(u32, u32), Stop> {
        let annot = &mut self.annot;
        match found.item.kind() {
            ResolvedKind::Binder(binder) => {
                let at = binder.0 as usize;
                match annot.scopes.binders.kind[at] {
                    BinderKind::Constructor | BinderKind::Label => {
                        let member = annot.scopes.binders.payload[at];
                        let (owner, position) = self.owner(member);
                        Ok((self.named_through(found.layer, owner)?, position))
                    }
                    BinderKind::Extension | BinderKind::ExtensionName => {
                        let binder = self.extension_binder(found.item);
                        let row = self.annot.scopes.binders.payload[binder as usize];
                        Ok((EXN, self.exception_through(found.layer, binder, row)?))
                    }
                    BinderKind::Let
                    | BinderKind::Variable
                    | BinderKind::Alias
                    | BinderKind::Index
                    | BinderKind::External
                    | BinderKind::RelativeExternal
                    | BinderKind::Type
                    | BinderKind::Module
                    | BinderKind::ModuleAlias
                    | BinderKind::FunctorParameter
                    | BinderKind::ModuleType
                    | BinderKind::ModuleTypeName => unreachable!("{NOT_A_MEMBER}"),
                }
            }
            ResolvedKind::Import(row) => {
                let unit = annot.scopes.imported_members[row as usize].origin & UNIT_MASK;
                let (segment, item) = annot.scopes.item(row);
                let member = item.payload;
                if member & EXTENSION_PAYLOAD != 0 {
                    let extension = member & !EXTENSION_PAYLOAD;
                    let row = segment.signature.extensions[extension as usize];
                    if !row.exception {
                        return Err(Stop::Declined(Declined::ExtensibleType));
                    }
                    let name = item.name;
                    let AnnotState {
                        foreign, modules, ..
                    } = &mut *annot.st;
                    let instance =
                        foreign.module_instance(annot.scopes, annot.units, modules, found.layer);
                    let exception = ForeignException {
                        unit,
                        extension,
                        instance,
                    };
                    let row = self
                        .decls
                        .exception_member(&mut self.annot, exception, name);
                    return Ok((EXN, row));
                }
                // The runs of the declarations are in their order; one without
                // members starts where the next one does and comes before it.
                let after = segment
                    .type_declarations
                    .partition_point(|declared| declared.members <= member);
                let declaration = after as u32 - 1;
                let first = segment.type_declarations[declaration as usize].members;
                let AnnotState {
                    declared,
                    foreign,
                    modules,
                    ..
                } = &mut *annot.st;
                let instance =
                    foreign.module_instance(annot.scopes, annot.units, modules, found.layer);
                let named = Named {
                    target: TypeTarget::Declared { unit, declaration },
                    instance,
                };
                let owner = foreign
                    .enter(annot.c, declared, annot.scopes, annot.units, named)
                    .map_err(Stop::Declined)?;
                Ok((owner, member - first))
            }
            ResolvedKind::Unit(_) => unreachable!("{NOT_A_MEMBER}"),
        }
    }

    /// `Annot::named_through`, O(1) for a name that is in scope by itself.
    fn named_through(&mut self, layer: u32, owner: u32) -> Result<u32, Stop> {
        if layer == NONE && self.annot.st.modules.is_empty() {
            return Ok(owner);
        }
        self.annot
            .named_through(layer, owner)
            .map_err(Stop::Declined)
    }

    /// The row in `Decls::members` of the exception `binder` of this unit, whose own is
    /// `row`, as the path just found names it: below an alias its arguments are of the
    /// types the alias names, so it has a row there, filled at once. One without an
    /// argument has one too: `E` and `A.E` are two constructors to a match, whose paths are
    /// compared (`Path.same`, compiler/ml/types.ml:301). Cost:
    /// `ForeignTypes::module_instance` and a probe, and the first time
    /// `ForeignTypes::own_member`.
    fn exception_through(&mut self, layer: u32, binder: u32, row: u32) -> Result<u32, Stop> {
        let member = self.decls.members[row as usize];
        let annot = &mut self.annot;
        if layer == NONE && annot.st.modules.is_empty() {
            return Ok(row);
        }
        let AnnotState {
            declared,
            foreign,
            modules,
            ..
        } = &mut *annot.st;
        let instance = foreign.module_instance(annot.scopes, annot.units, modules, layer);
        if instance == NONE {
            return Ok(row);
        }
        let known = foreign.instances.value(instance, binder);
        if known != NONE {
            return Ok(known);
        }
        if member.flags & MEMBER_INLINE != 0 {
            let new = self.decls.members.len() as u32;
            self.decls.members.push(member);
            self.decls.lift_through(annot, instance, row, new)?;
            self.decls.same_exception(row, new, instance);
            let instances = &mut self.annot.st.foreign.instances;
            instances.set_value(instance, binder, new);
            return Ok(new);
        }
        let mut types = Vec::with_capacity(member.types().len());
        foreign
            .own_member(
                annot.c,
                declared,
                annot.scopes,
                annot.units,
                instance,
                &self.decls.types[member.types()],
                &mut types,
            )
            .map_err(Stop::Declined)?;
        let first = self.decls.types.len() as u32;
        self.decls.types.extend_from_slice(&types);
        let new = self.decls.members.len() as u32;
        self.decls.members.push(MemberRow {
            types: first,
            ..member
        });
        self.decls.same_exception(row, new, instance);
        foreign.instances.set_value(instance, binder, new);
        Ok(new)
    }

    /// The binder of the extension constructor `item` is, or [`NONE`]. O(1).
    fn extension_binder(&self, item: Resolved) -> u32 {
        let ResolvedKind::Binder(binder) = item.kind() else {
            return NONE;
        };
        let binders = &self.annot.scopes.binders;
        match binders.kind[binder.0 as usize] {
            BinderKind::Extension => binder.0,
            BinderKind::ExtensionName => binders.payload[binder.0 as usize],
            _ => NONE,
        }
    }

    /// The uses of a member found in scope or by a path
    /// (`lookup_all_constructors`, compiler/ml/env.ml:1295-1303): the open it came
    /// through, with warning 45 when what the open hides belongs to another
    /// type (`check_shadowing`, 415-418).
    fn use_member(&mut self, found: Found, key: Key, owner: u32, loc: u32) -> Result<(), Stop> {
        if let Some(hidden) = self.annot.scopes.use_found(found, key, loc) {
            let (other, _) = self.resolve(hidden)?;
            if !self.same_type(owner, other) {
                self.annot.scopes.shadows(found.layer, key);
            }
        }
        self.use_type(owner);
        Ok(())
    }

    /// `mark_type_used` of a type (compiler/ml/env.ml:1222): one of the unit is
    /// used. At most 1 step.
    fn use_type(&mut self, owner: u32) {
        let owner = self.declared_type(owner);
        if let Some(&[binder, _]) = self.decls.uses.binders.get(owner as usize)
            && binder != NONE
        {
            self.annot.scopes.mark_type(Binder(binder));
        }
    }

    /// Whether a member of `owner` can be in scope as that of another type: `owner`
    /// repeats one (`Result.t`, whose `Ok` is that of `result`), or a type of the unit
    /// repeats `owner`. O(1) for a type without a manifest while none repeats any, else
    /// 1 step a manifest of the chain. (R6f)
    fn is_repeated(&mut self, owner: u32) -> bool {
        let c = &mut *self.annot.c;
        let info = c.types.info(owner);
        if info.manifest == NONE && info.flags & ALIAS == 0 && self.decls.uses.repeated.is_empty() {
            return false;
        }
        let end = c.types.end_of(&mut c.g, owner);
        end != owner || self.decls.uses.repeated.get(end as usize) == Some(&true)
    }

    /// `disambiguate_by_type` (compiler/ml/typecore.ml:1011-1016): the innermost
    /// candidate that belongs to the type of `owner`, used. 1 step a candidate up to
    /// it, as in OCaml. (R6f)
    fn innermost(
        &mut self,
        key: Key,
        table: Option<TableId>,
        owner: u32,
        loc: u32,
    ) -> Result<Option<(u32, u32)>, Stop> {
        let mut candidates = self.annot.scopes.candidates_of(table, key);
        while let Some(candidate) = self.annot.scopes.next_candidate(&mut candidates) {
            let (other, position) = self.resolve(candidate)?;
            if self.same_type(owner, other) {
                self.use_member(candidate, key, other, loc)?;
                return Ok(Some((other, position)));
            }
        }
        Ok(None)
    }

    /// A member of known type that is in scope through an open
    /// (compiler/ml/typecore.ml:1005-1010, 1035): the innermost candidate of the type
    /// is used, a re-export of it too, and answered: its type can have another name
    /// than the one known (`open! Again.S`, then `A` where a `Shapes.t` is expected).
    /// `None` when no open has one: then nothing tells a member in scope from one that
    /// is not, for there is no warning 40 (compiler/ext/warnings.ml).
    ///
    /// Cost: a `Scopes::search` an open layer younger than the type, and the members of
    /// the name in it, up to the layer that has it. So n uses below n opens cost n x n
    /// when only the outermost has the member, or none.
    fn opened(&mut self, key: Key, owner: u32, loc: u32) -> Result<Option<(u32, u32)>, Stop> {
        let scopes = &*self.annot.scopes;
        let mut layer = scopes.scopes[scopes.current as usize].opens;
        let bound = self.declared_type(owner);
        let bound = self.decls.uses.binders.get(bound as usize);
        let bound = bound.map_or(NONE, |binders| binders[1]);
        while layer != NONE {
            let row = self.annot.scopes.layers[layer as usize];
            if bound != NONE && row.mark <= bound {
                break;
            }
            let mut candidates = self.annot.scopes.candidates_of(Some(row.table), key);
            while let Some(candidate) = self.annot.scopes.next_candidate(&mut candidates) {
                let candidate = Found { layer, ..candidate };
                let (other, position) = self.resolve(candidate)?;
                if self.same_type(owner, other) {
                    self.use_member(candidate, key, other, loc)?;
                    return Ok(Some((other, position)));
                }
            }
            layer = row.older;
        }
        Ok(None)
    }

    /// `Name_choice.disambiguate` with the expected type known
    /// (compiler/ml/typecore.ml:1032-1061): the member of the declaration, or of a
    /// re-export of it. A path is looked up in its module only.
    ///
    /// Unqualified: [`Walker::position`] and [`Walker::opened`], whatever the
    /// number of types that have a member of the name; [`Walker::innermost`] of a type
    /// that is repeated. By a path: 1 step a
    /// member of the name in the module.
    fn of_type(
        &mut self,
        key: Key,
        table: Option<TableId>,
        known: Concrete,
        loc: u32,
    ) -> Result<(u32, u32), Stop> {
        let owner = known.declaration;
        let Some(table) = table else {
            let Some(position) = self.position(owner, key.name()) else {
                // `lookup_from_type` (978-990).
                self.use_type(owner);
                return Err(self.refuse(ErrorKind::WrongName, loc, key.0));
            };
            // A re-export in scope is answered for the type it repeats: it can be
            // private where that one is not, or say something else of a member. And the
            // type repeated for a re-export: `Error(_) as e` gives `e` its name.
            let found = match self.is_repeated(owner) {
                true => self.innermost(key, None, owner, loc)?,
                false => self.opened(key, owner, loc)?,
            };
            if let Some(found) = found {
                return Ok(found);
            }
            self.use_type(owner);
            return Ok((owner, position));
        };
        if let Some(found) = self.innermost(key, Some(table), owner, loc)? {
            return Ok(found);
        }
        match self.annot.scopes.search(table, key) {
            None => Err(self.unbound(key, loc)),
            Some(_) => Err(self.refuse(ErrorKind::NameTypeMismatch, loc, key.0)),
        }
    }

    /// [`Walker::of_type`] for an extensible type, which knows none of its
    /// constructors: the innermost in scope that belongs to it
    /// (`disambiguate_by_type`, 1011-1016), or the one of the module. They are
    /// walked under a key of their own, so no variant with a constructor of the name
    /// is met; what an open hides is asked of the name itself.
    ///
    /// 1 step an extension constructor of the name up to the answer, which is the
    /// first while `exn` is the one such type.
    fn of_open_type(
        &mut self,
        key: Key,
        table: Option<TableId>,
        known: Concrete,
        loc: u32,
    ) -> Result<Chosen, Stop> {
        let extension = Key::new(key.name(), Namespace::Extension);
        let mut candidates = self.annot.scopes.candidates_of(table, extension);
        while let Some(candidate) = self.annot.scopes.next_candidate(&mut candidates) {
            let (owner, position) = self.resolve(candidate)?;
            if self.same_type(known.declaration, owner) {
                self.use_member(candidate, key, owner, loc)?;
                return Ok(Chosen {
                    owner,
                    position,
                    binder: self.extension_binder(candidate.item),
                });
            }
        }
        self.use_type(known.declaration);
        // `lookup_from_type` (978-990) for a name, then 1040-1061 for a path.
        let Some(table) = table else {
            return Err(self.refuse(ErrorKind::WrongName, loc, key.0));
        };
        Err(match self.annot.scopes.search(table, key) {
            None => self.unbound(key, loc),
            Some(_) => self.refuse(ErrorKind::NameTypeMismatch, loc, key.0),
        })
    }

    /// `unbound_constructor_error`, `unbound_label_error`. O(1).
    #[cold]
    fn unbound(&mut self, key: Key, loc: u32) -> Stop {
        let kind = if key.namespace() == Namespace::Label as u32 {
            ErrorKind::UnboundLabel
        } else {
            ErrorKind::UnboundConstructor
        };
        self.refuse(kind, loc, key.0)
    }

    /// `found` and the candidates that are left, into `Members::candidates` for
    /// [`Walker::other_types`]. Only when warning 41 is on. 1 step a candidate.
    fn collect(&mut self, found: Found, rest: &mut Candidates) {
        let candidates = &mut self.decls.uses.candidates;
        candidates.clear();
        candidates.push(found);
        while let Some(found) = self.annot.scopes.next_candidate(rest) {
            candidates.push(found);
        }
    }

    /// `Constructor.disambiguate` for a pattern or an expression
    /// (compiler/ml/typecore.ml:1534-1556, 4680-4690), and the member filled. `usage`
    /// is `scope::PATTERN` or `scope::POSITIVE`; `expected` can be `Ty(NONE)`.
    /// `loc` is the node's, where a deprecated constructor is reported
    /// (1559, 4691).
    pub fn constructor(
        &mut self,
        lid: &Loc<LidentIdx>,
        expected: Ty,
        usage: u8,
        loc: u32,
    ) -> Result<u32, Stop> {
        let known = self.known_variant(expected)?;
        let path = self.annot.arena.get_longident(lid.txt);
        let (name, table) = self.member_path(path, None, lid.loc.0)?;
        self.choose_constructor(name, table, known, usage, [lid.loc.0, loc])
    }

    /// [`Walker::constructor`] of a name alone, written nowhere: a constructor of
    /// the pattern `...t` at `loc` (compiler/ml/typecore.ml:762-780). (R6b)
    pub fn constructor_named(
        &mut self,
        name: Name,
        expected: Ty,
        usage: u8,
        loc: u32,
    ) -> Result<u32, Stop> {
        let known = self.known_variant(expected)?;
        self.annot.st.modules.clear();
        self.choose_constructor(name, None, known, usage, [loc, loc])
    }

    /// `extract_concrete_variant` (424-428) of the type expected, which can be
    /// `Ty(NONE)`.
    fn known_variant(&mut self, expected: Ty) -> Result<Option<Concrete>, Stop> {
        let known = match expected.0 {
            NONE => None,
            _ => self.concrete(expected),
        };
        Ok(match known {
            Some(known) => match self.members_of(known.declaration).kind {
                VARIANT | OPEN => Some(known),
                _ => None,
            },
            None => None,
        })
    }

    /// The end of [`Walker::constructor`]: the constructor `name` of the module
    /// `table`, written at the first place, of the node at the second.
    ///
    /// Without a known type the first candidate is taken;
    /// the others are read when warning 41 is on.
    fn choose_constructor(
        &mut self,
        name: Name,
        table: Option<TableId>,
        known: Option<Concrete>,
        usage: u8,
        [written, loc]: [u32; 2],
    ) -> Result<u32, Stop> {
        let key = Key::new(name, Namespace::Constructor);
        let chosen = match known {
            Some(known) if self.members_of(known.declaration).kind == OPEN => {
                self.of_open_type(key, table, known, written)?
            }
            Some(known) => {
                let (owner, position) = self.of_type(key, table, known, written)?;
                self.chosen(owner, position, NONE)
            }
            None => {
                let warns = self.annot.scopes.warning_sets.on(41);
                self.first(key, table, written, warns)?
            }
        };
        self.used_constructor(chosen, usage, loc)
    }

    /// The constructor chosen: its use and, at `loc`, its deprecation
    /// ([`Walker::constructor`]). [`Walker::member`] and at most 1 step.
    pub fn used_constructor(&mut self, chosen: Chosen, usage: u8, loc: u32) -> Result<u32, Stop> {
        let owner = chosen.owner;
        let member = self.member(owner, chosen.position)?;
        if chosen.binder != NONE {
            self.annot.scopes.mark(Binder(chosen.binder), usage);
        }
        self.warn_deprecated(member, owner, loc);
        Ok(member)
    }

    /// `check_deprecated` of a constructor of `owner` (compiler/ml/typecore.ml:1559,
    /// 4691). O(1).
    pub fn warn_deprecated(&mut self, member: u32, owner: u32, loc: u32) {
        if self.decls.members[member as usize].flags & MEMBER_WARNS != 0 {
            let scopes = &mut *self.annot.scopes;
            scopes.warn(WarningKind::DeprecatedMember, loc, member, owner);
        }
    }

    /// `Typetexp.find_constructor` (compiler/ml/typetexp.ml:109) of a rebinding: the
    /// first constructor of the name, used and marked as built. It is not
    /// reported as deprecated, and nothing is ambiguous. (R5b-6)
    pub fn first_constructor(&mut self, lid: &Loc<LidentIdx>) -> Result<Chosen, Stop> {
        let path = self.annot.arena.get_longident(lid.txt);
        let (name, table) = self.member_path(path, None, lid.loc.0)?;
        let key = Key::new(name, Namespace::Constructor);
        let chosen = self.first(key, table, lid.loc.0, false)?;
        if chosen.binder != NONE {
            self.annot.scopes.mark(Binder(chosen.binder), POSITIVE);
        }
        Ok(chosen)
    }

    /// The constructor of `owner` at `position`, whose binder is `extension` for one
    /// of an extensible type; that of a variant follows from its place. O(1).
    fn chosen(&self, owner: u32, position: u32, extension: u32) -> Chosen {
        let binder = if owner == EXN {
            extension
        } else {
            let declared = self.declared_type(owner);
            match self.decls.uses.binders.get(declared as usize) {
                Some(&[_, first]) if first != NONE => first + position,
                Some(_) | None => NONE,
            }
        };
        Chosen {
            owner,
            position,
            binder,
        }
    }

    /// `disambiguate` without a known type (1018-1030) and no other labels to
    /// go by. `warns`: that it is ambiguous is said.
    pub fn first(
        &mut self,
        key: Key,
        table: Option<TableId>,
        loc: u32,
        warns: bool,
    ) -> Result<Chosen, Stop> {
        let mut candidates = self.annot.scopes.candidates_of(table, key);
        let Some(found) = self.annot.scopes.next_candidate(&mut candidates) else {
            return Err(self.unbound(key, loc));
        };
        let (owner, position) = self.resolve(found)?;
        if warns {
            self.collect(found, &mut candidates);
            let row = self.other_types(owner, 0, false, Fit::No)?;
            self.warn_ambiguous(&[key.name()], row, loc, false);
        }
        self.use_member(found, key, owner, loc)?;
        let extension = self.extension_binder(found.item);
        Ok(self.chosen(owner, position, extension))
    }

    /// `ambiguous_types` (compiler/ml/typecore.ml:996-1003): the types of the
    /// candidates collected that fit at least `fit`, `owner` first and each
    /// once, as a run of `Members::chosen` from the answer on; empty when there is
    /// one. Only when warning 41 is on. 1 step a candidate and type found
    /// before it, as in OCaml.
    fn other_types(
        &mut self,
        owner: u32,
        written: usize,
        closed: bool,
        fit: Fit,
    ) -> Result<usize, Stop> {
        let start = self.decls.uses.chosen.len();
        self.decls.uses.chosen.push(owner);
        let mut at = 1;
        while let Some(&found) = self.decls.uses.candidates.get(at) {
            at += 1;
            let (other, _) = self.resolve(found)?;
            if fit != Fit::No && self.fit(other, written, closed)? < fit {
                continue;
            }
            let end = self.decls.uses.chosen.len();
            if !(start..end).any(|at| self.same_type(self.decls.uses.chosen[at], other)) {
                self.decls.uses.chosen.push(other);
            }
        }
        if self.decls.uses.chosen.len() == start + 1 {
            self.decls.uses.chosen.truncate(start);
        }
        Ok(start)
    }

    /// Warning 41 of `names` for the types from `types` on in
    /// `Members::chosen`, which are taken off; none when there are none.
    fn warn_ambiguous(&mut self, names: &[Name], types: usize, loc: u32, record: bool) {
        let uses = &mut self.decls.uses;
        if uses.chosen.len() == types {
            return;
        }
        let a = uses.ambiguous.len() as u32;
        uses.ambiguous.push(names.len() as u32);
        uses.ambiguous.extend(names.iter().map(|name| name.0));
        uses.ambiguous.push((uses.chosen.len() - types) as u32);
        uses.ambiguous.extend_from_slice(&uses.chosen[types..]);
        uses.ambiguous.push(u32::from(record));
        uses.chosen.truncate(types);
        self.annot
            .scopes
            .warn(WarningKind::AmbiguousName, loc, a, 0);
    }

    /// Whether the record `owner` has every label of the record being chosen
    /// (`Members::written` from `written` on) and, when it is `closed`, whether
    /// every mandatory one is written (compiler/ml/typecore.ml:1097-1115). The answer
    /// is kept for the record. O(1), the first time one [`Walker::position`] a
    /// label.
    fn fit(&mut self, owner: u32, written: usize, closed: bool) -> Result<Fit, Stop> {
        let at = owner as usize;
        let uses = &mut self.decls.uses;
        if at >= uses.judged.len() {
            uses.judged.resize(at + 1, 0);
        }
        if uses.judged[at] >> 2 == uses.judgement {
            return Ok(match uses.judged[at] & 3 {
                0 => Fit::No,
                1 => Fit::Labels,
                _ => Fit::Whole,
            });
        }
        let count = self.decls.uses.written.len() - written;
        let mut fit = Fit::Whole;
        for label in written..self.decls.uses.written.len() {
            let name = self.decls.uses.written[label];
            if self.position(owner, name).is_none() {
                fit = Fit::No;
                break;
            }
        }
        if fit == Fit::Whole && closed {
            let mandatory = self.all_labels(owner).mandatory;
            let len = self.members_of(owner).len;
            let whole = if mandatory == len {
                count as u32 == len
            } else {
                count as u32 >= mandatory
            };
            if !whole {
                fit = Fit::Labels;
            }
        }
        let uses = &mut self.decls.uses;
        uses.judged[at] = uses.judgement << 2 | fit as u32;
        Ok(fit)
    }

    /// The labels of a record expression or pattern
    /// (`disambiguate_record_elem_list`, compiler/ml/typecore.ml:1132-1184, with the
    /// qualifier of `type_record_elem_list`, 1210-1223): the members are
    /// `Members::chosen`, in the order written. `closed` is a record expression
    /// without a spread; `known` the declaration of the record's type.
    ///
    /// Known: [`Walker::of_type`] a label. Else the candidates of the first
    /// label are walked, innermost first, until a type fits; the other labels
    /// are looked up in that type, by name, when they have the same qualifier.
    pub fn labels(
        &mut self,
        lids: impl Iterator<Item = Loc<LidentIdx>>,
        known: Option<Concrete>,
        closed: bool,
        loc: u32,
    ) -> Result<(), Stop> {
        let arena = self.annot.arena;
        self.decls.uses.chosen.clear();
        let first = self.decls.uses.written.len();
        let mut qualifier = None;
        let mut uniform = true;
        for lid in lids {
            #[cfg(test)]
            super::steps::tick();
            let last = match arena.get_longident(lid.txt) {
                Longident::Lident(last) => *last,
                Longident::Ldot(prefix, last) => {
                    // Two paths can be one path; asking costs more than looking
                    // each of the labels up.
                    uniform = uniform && qualifier.is_none();
                    qualifier.get_or_insert(&**prefix);
                    *last
                }
                Longident::Lapply(..) => {
                    return Err(Stop::Declined(Declined::FunctorApplication));
                }
            };
            let name = self.name(last);
            self.decls.uses.written.push(name);
            self.decls.uses.written_at.push(lid);
        }
        self.decls.uses.judgement += 1;
        let count = self.decls.uses.written.len() - first;
        let mut fitting = None;
        let mut ambiguous = Vec::new();
        for at in first..first + count {
            #[cfg(test)]
            super::steps::tick();
            let lid = self.decls.uses.written_at[at];
            let place = lid.loc.0;
            let name = self.decls.uses.written[at];
            let key = Key::new(name, Namespace::Label);
            if let Some(owner) = fitting {
                // The type that fits the first label is, for a label with the
                // same qualifier, the innermost that fits too. A path does not
                // see what is opened.
                let position = self.position(owner, name).expect("it has every label");
                let opened = match qualifier {
                    Some(_) => None,
                    None => self.opened(key, owner, place)?,
                };
                let (owner, position) = opened.unwrap_or((owner, position));
                let member = self.member(owner, position)?;
                self.decls.uses.chosen.push(member);
                continue;
            }
            let (_, table) = self.member_path(arena.get_longident(lid.txt), qualifier, place)?;
            if let Some(known) = known {
                let (owner, position) = self.of_type(key, table, known, place)?;
                let member = self.member(owner, position)?;
                self.decls.uses.chosen.push(member);
                continue;
            }
            let mut candidates = self.annot.scopes.candidates_of(table, key);
            let (mut best, mut fit) = (None, Fit::No);
            while fit != Fit::Whole
                && let Some(found) = self.annot.scopes.next_candidate(&mut candidates)
            {
                let (owner, _) = self.resolve(found)?;
                let this = self.fit(owner, first, closed)?;
                if best.is_none() || this > fit {
                    (best, fit) = (Some(found), this);
                }
            }
            let Some(found) = best else {
                return Err(self.unbound(key, place));
            };
            let (owner, position) = self.resolve(found)?;
            if fit == Fit::Whole {
                if self.annot.scopes.warning_sets.on(41) {
                    // The candidates before this one do not fit.
                    self.collect(found, &mut candidates);
                    let types = self.other_types(owner, first, closed, Fit::Whole)?;
                    if self.decls.uses.chosen.len() > types {
                        let types = self.decls.uses.chosen.split_off(types);
                        ambiguous.push((name, types));
                    }
                }
                self.use_member(found, key, owner, place)?;
                if uniform && !self.annot.scopes.warning_sets.on(41) {
                    fitting = Some(owner);
                }
            }
            let member = self.member(owner, position)?;
            self.decls.uses.chosen.push(member);
        }
        self.decls.uses.written.truncate(first);
        self.decls.uses.written_at.truncate(first);
        if !ambiguous.is_empty() {
            self.ambiguous_record(ambiguous, loc);
        }
        Ok(())
    }

    /// Warning 41 of a record, once when all its labels belong to one type
    /// (1165-1183). Only when the warning is on.
    #[cold]
    fn ambiguous_record(&mut self, ambiguous: Vec<(Name, Vec<u32>)>, loc: u32) {
        let chosen = self.decls.uses.chosen.clone();
        let mut owners = chosen.iter().map(|&member| self.owner(member).0);
        let first = owners.next().expect("an ambiguous label");
        let owners: Vec<u32> = owners.collect();
        let types = self.decls.uses.chosen.len();
        if owners.iter().all(|&owner| self.same_type(first, owner)) {
            let names: Vec<Name> = ambiguous.iter().map(|row| row.0).collect();
            self.decls.uses.chosen.extend_from_slice(&ambiguous[0].1);
            self.warn_ambiguous(&names, types, loc, true);
        } else {
            for (name, others) in ambiguous {
                self.decls.uses.chosen.extend_from_slice(&others);
                self.warn_ambiguous(&[name], types, loc, false);
            }
        }
    }

    /// The label of a field read or assigned (`type_label_access`,
    /// compiler/ml/typecore.ml:4246-4274, without the record): the member, and whether
    /// the type of the record was known.
    pub fn label(&mut self, lid: &Loc<LidentIdx>, record: Ty) -> Result<(u32, bool), Stop> {
        let known = match self.concrete(record) {
            Some(known) if self.members_of(known.declaration).kind == RECORD => Some(known),
            Some(_) | None => None,
        };
        let path = self.annot.arena.get_longident(lid.txt);
        let (name, table) = self.member_path(path, None, lid.loc.0)?;
        let key = Key::new(name, Namespace::Label);
        let (owner, position) = match known {
            Some(known) => self.of_type(key, table, known, lid.loc.0)?,
            None => {
                let warns = self.annot.scopes.warning_sets.on(41);
                let first = self.first(key, table, lid.loc.0, warns)?;
                (first.owner, first.position)
            }
        };
        Ok((self.member(owner, position)?, known.is_some()))
    }
}

/// Why no other binder is met: the key is one of constructors or of labels.
const NOT_A_MEMBER: &str = "a name of a constructor or a label is one";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Concrete>(), 8);
        assert_eq!(std::mem::size_of::<Run>(), 16);
        assert_eq!(std::mem::size_of::<Index>(), 16);
    }

    #[test]
    fn an_index_finds_each_of_its_names() {
        let pairs: Vec<[u32; 2]> = (0..100).map(|at| [at * 2, 99 - at]).collect();
        for name in 0..200 {
            let found = (name % 2 == 0).then_some(99 - name / 2);
            assert_eq!(search(&pairs, Name(name)), found);
        }
        assert_eq!(search(&[], Name(1)), None);
    }
}
