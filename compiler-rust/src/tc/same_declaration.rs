//! Inclusion between two type declarations (`Includecore.type_declarations`,
//! compiler/ml/includecore.ml:562-706; CHECKER_REWRITE.md 10.27, decision 267): one of
//! the unit with the one its interface has, and a re-export with the one it repeats.
//!
//! Either side is one of this unit or of another, and is read into a [`Shape`] first.
//! The parameters, the manifest and the members of a published one are roots
//! of one template and are translated in one session, so its members
//! share its parameters, as `Ctype.equal` needs (PR#7378).
//!
//! What a declaration of the unit cannot have yet is not asked of it: the scan
//! declines `..` (`unit::unbuilt`). One of another unit can have it, and no comparison
//! has two of those. An inline record is compared as a record is, field by field.

use std::collections::HashMap;
use std::ops::Range;

use super::decl::{
    ABSTRACT, Decls, IMMEDIATE, MEMBER_ARGS_SHIFT, MEMBER_INLINE, MEMBER_MUTABLE, MEMBER_OPTIONAL,
    MEMBER_RESULT, MEMBER_WARNS, MEMBER_WARNS_QUIETLY, MemberRow, NOT_LOCAL, OPEN, PRIVATE, RECORD,
    RECORD_ARRAY, STATED, VARIANT, own_type, predefined_index,
};
use super::decl_properties::{INJECTIVE, INV, NEG, POS};
use super::expand::{ExpandMode, MAY_NEG, MAY_POS};
use super::foreign::{Origin, is_deprecated};
use super::graph::{CONSTR, NONE, Node, Ty, VAR};
use super::include::Tables;
use super::name_table::{Name, NameTable};
use super::rows::{cell_mutable, cell_repr, field_repr, field_types};
use super::scope::{Binder, DEPRECATED, POSITIVE, PRIVATIZE, Resolved, Scopes, WarningKind};
use super::segment::{
    ConstructorArgumentsRow, DECL_IMMEDIATE, DECL_PRIVATE, DECL_UNBOXED, DeclarationKind, EXTENDED,
    ExtraDescriptor, LiteralRow, RecordRepresentationRow, RowFieldKind, RuntimeConstructorRow,
    Segment,
};
use super::unify::Checker;
use super::walk::typetexp::Annot;
use super::{Declined, Stop};
use crate::types::variant_runtime::{Block, BlockType, ConstructorCase, LiteralTag, ValueShape};

/// One way in which two declarations differ (`type_mismatch`), in the order OCaml
/// reports them. `have` and `want` are positions of members.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Difference {
    Arity,
    Privacy,
    Constraint,
    Manifest,
    /// `Not_undefined`: the wanted one is `@notUndefined`, and this one can be.
    NotUndefined,
    /// `Runtime_annotation`: the wanted one states values of another kind.
    RuntimeAnnotation,
    /// One is `@unboxed`.
    Unboxed,
    TagName,
    Kind,
    /// Fields of different types, or as many arguments of different types.
    MemberType {
        have: u32,
    },
    ConstructorArity {
        have: u32,
    },
    /// `Constructor_record`: the `len` differences after this one are those of the inline
    /// records of the constructor, and their `have` and `want` positions of fields.
    ConstructorRecord {
        have: u32,
        len: u32,
    },
    ConstructorTag {
        have: u32,
    },
    Mutable {
        have: u32,
    },
    Optional {
        have: u32,
    },
    RuntimeName {
        have: u32,
    },
    Renamed {
        have: u32,
        want: u32,
    },
    OnlyHave {
        have: u32,
    },
    OnlyWanted {
        want: u32,
    },
    /// The members both have are in another order.
    Order,
    RecordRepresentation,
    Immediate,
    Variance,
}

/// Two lists of members lined up by name (`aligned`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Aligned {
    Both { have: u32, want: u32 },
    Renamed { have: u32, want: u32 },
    OnlyHave { have: u32 },
    OnlyWanted { want: u32 },
}

/// What a constructor is at run time: its literal or tag, and of one that is its argument
/// what values that has.
type Case = (LiteralTag, Option<BlockType>);

/// Where the constructors and labels of a [`Shape`] are declared.
#[derive(Clone, Copy)]
enum Members {
    /// In another unit, and nothing here names it.
    Unnamed,
    /// In this unit: the first of their binders.
    Own(u32),
    /// In another unit whose module the unit has under a name: the item of the type.
    Import(Resolved),
}

/// Which way two declarations are compared.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Direction {
    Include,
    /// The two sides of an inclusion swapped (`check_modtype_equiv`,
    /// compiler/ml/includemod.ml:426), while the rows of the types say what the wanted
    /// declarations do. `manifest`: that of the wanted declaration, not strengthened.
    Reverse {
        manifest: Ty,
    },
    /// `~equality:true`: what a re-export repeats.
    Repeat,
}

/// The side of an inclusion that has the types.
#[derive(Clone, Copy)]
pub enum Have {
    /// A type of the unit.
    Own { type_index: u32 },
    /// A declaration of another unit that a module of this one shows.
    Import {
        type_index: u32,
        origin: Origin,
        declaration: u32,
        item: Resolved,
    },
}

/// The side of an inclusion that has the exceptions: a row of `Decls::members`, or one of
/// another unit's `extensions`.
#[derive(Clone, Copy)]
pub enum HaveException<'s> {
    Own(u32),
    Import {
        origin: Origin,
        segment: &'s Segment,
        extension: u32,
    },
}

/// A declaration while it is compared, of the unit or of another.
struct Shape {
    /// The type index this unit has for it, or [`NONE`]: the wanted one, and one that a
    /// re-export repeats.
    own: u32,
    source: Members,
    kind: u8,
    /// [`PRIVATE`], [`IMMEDIATE`] and [`RECORD_ARRAY`].
    flags: u8,
    arity: usize,
    unboxed: bool,
    /// Its `@tag`.
    tag_name: Option<String>,
    /// What it states about its values at run time.
    shape: ValueShape,
    /// Of each constructor, or empty: each is represented by its name.
    cases: Vec<Case>,
    /// Of each of [`Shape::labels`], its name at run time.
    names: Vec<Name>,
    /// The fields of the inline records of a variant, one constructor's after another's.
    fields: Vec<MemberRow>,
    /// Of each constructor with an inline record, in their order: its position, and that
    /// of its first field in `fields` and the number of them.
    records: Vec<[u32; 3]>,
    manifest: Ty,
    /// The parameters, then the types [`Shape::members`] name.
    types: Vec<Ty>,
    /// `result` is not set.
    members: Vec<MemberRow>,
    /// Of each parameter.
    variances: Vec<u8>,
}

/// The differences found by the last comparison, and its scratch.
#[derive(Default)]
pub struct Declarations {
    pub differences: Vec<Difference>,
    have: Shape,
    want: Shape,
    /// The rows of `SignaturePools::roots` a published one is translated from.
    roots: Vec<u32>,
    aligned: Vec<Aligned>,
    /// `aligned` of the constructors while the fields of one are compared.
    constructors: Vec<Aligned>,
    /// The two lists of a call of `Checker::equal`.
    left: Vec<Ty>,
    right: Vec<Ty>,
}

impl Default for Shape {
    fn default() -> Self {
        Self {
            own: NONE,
            source: Members::Unnamed,
            kind: ABSTRACT,
            flags: 0,
            arity: 0,
            unboxed: false,
            tag_name: None,
            shape: ValueShape::Unstated,
            cases: Vec::new(),
            names: Vec::new(),
            fields: Vec::new(),
            records: Vec::new(),
            manifest: Ty(NONE),
            types: Vec::new(),
            members: Vec::new(),
            variances: Vec::new(),
        }
    }
}

impl Shape {
    /// O(1). The pattern names every field.
    fn clear(&mut self) {
        let Shape {
            own,
            source,
            kind,
            flags,
            arity,
            unboxed,
            tag_name,
            shape,
            cases,
            names,
            fields,
            records,
            manifest,
            types,
            members,
            variances,
        } = self;
        *own = NONE;
        *source = Members::Unnamed;
        *kind = ABSTRACT;
        *flags = 0;
        *arity = 0;
        *unboxed = false;
        *tag_name = None;
        *shape = ValueShape::Unstated;
        cases.clear();
        names.clear();
        fields.clear();
        records.clear();
        *manifest = Ty(NONE);
        types.clear();
        members.clear();
        variances.clear();
    }

    fn private(&self) -> bool {
        self.flags & PRIVATE != 0
    }

    fn params(&self) -> &[Ty] {
        &self.types[..self.arity]
    }

    /// The labels of a record, or the fields of all inline records of a variant.
    fn labels(&self) -> &[MemberRow] {
        match self.kind {
            RECORD => &self.members,
            _ => &self.fields,
        }
    }

    /// The fields of the inline record of the constructor at `member`, in `labels`. A
    /// binary search.
    fn record(&self, member: u32) -> Range<u32> {
        let row = self.records.binary_search_by_key(&member, |row| row[0]);
        let [_, first, len] = self.records[row.expect("a row for each flag")];
        first..first + len
    }

    /// The fields of the inline record of the constructor `member` of the unit, which
    /// stands at `position`. 1 step a field.
    fn read_fields(&mut self, decls: &Decls, c: &Checker, member: u32, position: u32) {
        let record = decls.rows[decls.inline_type(&c.g, member) as usize];
        let first = self.fields.len() as u32;
        self.records.push([position, first, record.member_len]);
        for at in record.members..record.members + record.member_len {
            #[cfg(test)]
            super::steps::tick();
            let label = decls.members[at as usize];
            let types = self.types.len() as u32;
            self.names.push(decls.runtime_name(at));
            self.types.extend_from_slice(&decls.types[label.types()]);
            self.fields.push(MemberRow { types, ..label });
        }
    }

    /// The label `row` of `segment`, whose type is root `types` of those being
    /// translated. O(1), and two names interned.
    fn translate_label(
        &mut self,
        names: &mut NameTable,
        segment: &Segment,
        row: u32,
        types: u32,
    ) -> MemberRow {
        let pools = &segment.signature;
        let label = pools.labels[row as usize];
        let text = segment.text(pools.identifiers[label.ident as usize].name);
        let name = match label.runtime_name {
            NONE => text,
            name => segment.text(name),
        };
        self.names.push(names.intern(name));
        MemberRow {
            name: names.intern(text),
            result: Ty(NONE),
            types,
            flags: 1 << MEMBER_ARGS_SHIFT
                | if label.mutable { MEMBER_MUTABLE } else { 0 }
                | if label.optional { MEMBER_OPTIONAL } else { 0 },
        }
    }

    /// The types of a member, without a stated result. O(1).
    fn types_of(&self, member: u32) -> &[Ty] {
        &self.types[self.members[member as usize].types()]
    }

    /// What a constructor is at run time. O(1) and its text.
    fn case(&self, scopes: &Scopes, member: u32) -> Case {
        self.cases.get(member as usize).cloned().unwrap_or_else(|| {
            let name = scopes.names.text(self.members[member as usize].name);
            (LiteralTag::String(name.to_owned()), None)
        })
    }

    /// The declaration of a type index of the unit or of a predefined variant. 1 step a
    /// member, and one load a type.
    fn read(&mut self, tables: &Tables<'_>, type_index: u32) {
        self.clear();
        let row = tables.decls.rows[type_index as usize];
        self.own = type_index;
        let [_, first] = tables.decls.uses.binders[type_index as usize];
        self.source = Members::Own(first);
        self.kind = row.kind;
        self.flags = row.flags & (PRIVATE | IMMEDIATE);
        if row.kind == RECORD && row.flags & STATED == 0 {
            self.flags |= row.flags & RECORD_ARRAY;
        }
        if let Some(represented) = tables.decls.representation(type_index) {
            self.unboxed = represented.unboxed;
            if let Some(layout) = &represented.layout {
                self.unboxed |= layout.unboxed;
                self.tag_name.clone_from(&layout.matching_facts.tag_name);
                self.cases.extend(layout.constructors.iter().map(case_of));
            }
        } else {
            // The one predefined type that is (compiler/ml/predef.ml:365).
            const UNKNOWN: u32 = predefined_index("unknown");
            self.unboxed = type_index == UNKNOWN;
        }
        self.arity = usize::from(row.arity);
        self.manifest = row.manifest;
        let members = row.members as usize..(row.members + row.member_len) as usize;
        let members = &tables.decls.members[members];
        if row.params != NONE {
            let first = row.params as usize;
            self.types
                .extend_from_slice(&tables.decls.params[first..first + self.arity]);
        } else if let Some(member) = members.first() {
            // A predefined one has its parameters in the results of its members only.
            self.types
                .extend_from_slice(arguments(tables.c, member.result));
        }
        for (at, member) in (row.members..).zip(members) {
            #[cfg(test)]
            super::steps::tick();
            if row.kind == RECORD {
                self.names.push(tables.decls.runtime_name(at));
            }
            let types = self.types.len() as u32;
            self.types
                .extend_from_slice(&tables.decls.types[member.types()]);
            self.types
                .extend(member.stated().map(|at| tables.decls.types[at]));
            self.members.push(MemberRow { types, ..*member });
            if row.kind == VARIANT && member.flags & MEMBER_INLINE != 0 {
                self.read_fields(tables.decls, tables.c, at, at - row.members);
            }
        }
        let first = tables.c.types.variances[type_index as usize] as usize;
        self.variances
            .extend_from_slice(&tables.c.types.occurs[first..first + self.arity]);
    }

    /// What `Mtype.strengthen_sig` makes of a type of a module that is a private
    /// abbreviation: a public one of the type itself (compiler/ml/mtype.ml:54-69). One
    /// without a manifest is compared with itself in [`Declarations::manifests`]. O(1).
    fn strengthen(&mut self, c: &mut Checker) {
        if self.kind == ABSTRACT && self.private() && self.manifest.0 != NONE {
            self.flags &= !PRIVATE;
            self.manifest = own_type(&mut c.g, self.own, self.params());
        }
    }

    /// The declaration `declaration` of another unit. 1 step a member and one name
    /// interned, its attributes, and the translation of its types.
    fn translate(
        &mut self,
        tables: &mut Tables<'_>,
        roots: &mut Vec<u32>,
        origin: Origin,
        segment: &Segment,
        declaration: u32,
    ) -> Result<(), Stop> {
        self.clear();
        roots.clear();
        let pools = &segment.signature;
        let decl = segment.type_declarations[declaration as usize];
        let details = pools.type_details[declaration as usize];
        self.arity = usize::from(decl.arity);
        self.unboxed = decl.flags & DECL_UNBOXED != 0;
        self.shape = segment.value_shape(details.shape);
        for (bit, flag) in [(DECL_PRIVATE, PRIVATE), (DECL_IMMEDIATE, IMMEDIATE)] {
            if decl.flags & bit != 0 {
                self.flags |= flag;
            }
        }
        self.kind = match decl.kind {
            DeclarationKind::Abstract => ABSTRACT,
            DeclarationKind::Open => OPEN,
            DeclarationKind::Record => {
                let representation = pools.record_representations[details.representation as usize];
                if representation == RecordRepresentationRow::Array {
                    self.flags |= RECORD_ARRAY;
                }
                RECORD
            }
            DeclarationKind::Variant => {
                let layout = pools.layouts[details.representation as usize];
                self.unboxed |= layout.unboxed;
                if layout.tag_name != NONE {
                    self.tag_name = Some(segment.text(layout.tag_name).to_owned());
                }
                let cases = segment.cases(declaration);
                if !cases.iter().all(|case| is_plain(segment, case)) {
                    let cases = cases.iter().map(|&case| foreign_case(segment, case));
                    self.cases.extend(cases);
                }
                VARIANT
            }
        };
        roots.extend(decl.params..decl.params + u32::from(decl.arity));
        if decl.manifest != NONE {
            roots.push(decl.manifest);
        }
        // Where the types of the members start once the manifest is taken out.
        let manifest = u32::from(decl.manifest != NONE);
        for at in 0..decl.member_len {
            #[cfg(test)]
            super::steps::tick();
            let member = segment.members[(decl.members + at) as usize];
            let types = roots.len() as u32 - manifest;
            if self.kind == RECORD {
                roots.push(pools.labels[member.args as usize].ty);
                let names = &mut tables.scopes.names;
                let label = self.translate_label(names, segment, member.args, types);
                self.members.push(label);
                continue;
            }
            let constructor = pools.constructors[member.args as usize];
            let arguments = pools.constructor_arguments[constructor.arguments as usize];
            let mut flags = match arguments {
                ConstructorArgumentsRow::Tuple(arguments) => {
                    roots.extend(arguments.start..arguments.start + arguments.len);
                    arguments.len << MEMBER_ARGS_SHIFT
                }
                ConstructorArgumentsRow::Record(_) => MEMBER_INLINE,
            };
            if constructor.result != NONE {
                roots.push(constructor.result);
                flags |= MEMBER_RESULT;
            }
            if is_deprecated(segment, constructor.attributes) {
                flags |= MEMBER_WARNS;
            }
            self.members.push(MemberRow {
                name: tables.scopes.names.intern(segment.text(member.name)),
                result: Ty(NONE),
                types,
                flags,
            });
            if let ConstructorArgumentsRow::Record(labels) = arguments {
                self.translate_fields(tables, roots, segment, labels, [at, manifest]);
            }
        }
        self.roots(tables, origin, roots)?;
        if decl.manifest != NONE {
            self.manifest = self.types.remove(self.arity);
        }
        self.variances
            .extend_from_slice(&pools.variance[decl.variance as usize..][..self.arity]);
        Ok(())
    }

    /// The labels `labels` of the inline record of the constructor at `position`; their
    /// types are roots, the first `before` of which are taken out. 1 step a field.
    fn translate_fields(
        &mut self,
        tables: &mut Tables<'_>,
        roots: &mut Vec<u32>,
        segment: &Segment,
        labels: super::segment::Range,
        [position, before]: [u32; 2],
    ) {
        let first = self.fields.len() as u32;
        self.records.push([position, first, labels.len]);
        for row in labels.start..labels.start + labels.len {
            #[cfg(test)]
            super::steps::tick();
            let types = roots.len() as u32 - before;
            roots.push(segment.signature.labels[row as usize].ty);
            let label = self.translate_label(&mut tables.scopes.names, segment, row, types);
            self.fields.push(label);
        }
    }

    /// The types of `roots` in `types`, translated in one session.
    fn roots(
        &mut self,
        tables: &mut Tables<'_>,
        origin: Origin,
        roots: &[u32],
    ) -> Result<(), Stop> {
        tables
            .st
            .foreign
            .roots(
                tables.c,
                &mut tables.st.declared,
                tables.scopes,
                tables.units,
                origin,
                roots,
                &mut self.types,
            )
            .map_err(Stop::Declined)
    }
}

/// The arguments of `ty`, a representative that is a constructor node. O(1).
fn arguments(c: &Checker, ty: Ty) -> &[Ty] {
    let node = c.g.nodes[ty.0 as usize];
    debug_assert_eq!(node.tag(), CONSTR);
    let first = node.b as usize + 1;
    &c.g.lists[first..first + node.arity() as usize]
}

/// [`Case`] of a constructor of the unit. O(1) and its text.
fn case_of(case: &ConstructorCase) -> Case {
    match case {
        ConstructorCase::Constant(tag) => (tag.literal.clone(), None),
        ConstructorCase::Block(Block::Tagged(block)) => (block.tag.literal.clone(), None),
        ConstructorCase::Block(Block::Untagged { tag, block_type }) => {
            (tag.literal.clone(), Some(block_type.clone()))
        }
    }
}

/// [`Case`] of a constructor of another unit. O(1), its text, and the ancestors of a class.
fn foreign_case(segment: &Segment, case: RuntimeConstructorRow) -> Case {
    match case {
        RuntimeConstructorRow::Constant { literal, .. }
        | RuntimeConstructorRow::Tagged { literal, .. } => (segment.literal(literal), None),
        RuntimeConstructorRow::Untagged {
            literal,
            block_type,
            ..
        } => (
            segment.literal(literal),
            Some(segment.block_type(block_type)),
        ),
    }
}

/// Whether a constructor of another unit is represented by its name, as one without an
/// attribute. O(1) and the name.
pub(super) fn is_plain(segment: &Segment, case: &RuntimeConstructorRow) -> bool {
    match *case {
        RuntimeConstructorRow::Constant { name, literal }
        | RuntimeConstructorRow::Tagged { name, literal, .. } => {
            match segment.signature.literals[literal as usize] {
                LiteralRow::String(text) => segment.text(text) == segment.text(name),
                _ => false,
            }
        }
        RuntimeConstructorRow::Untagged { .. } => false,
    }
}

/// A tag of a variant as it is now, and where its types are.
struct Tag {
    name: u32,
    kind: RowFieldKind,
    types: std::ops::Range<usize>,
}

/// `row_repr` of the variant `node`: its tags by the number of their names, whether it
/// is closed, and `row_more`. The types go to `types`. 1 step a tag, and the sort.
fn tags_of(c: &mut Checker, mut node: Node, types: &mut Vec<Ty>) -> (Vec<Tag>, bool, Ty) {
    let mut tags = Vec::new();
    let (mut closed, mut more) = (false, Ty(NONE));
    while node.head & EXTENDED != 0
        && let ExtraDescriptor::Variant(row) = c.extras.descriptors[node.a as usize]
    {
        let row = c.extras.variants[row as usize];
        for at in row.fields.start..row.fields.start + row.fields.len {
            #[cfg(test)]
            super::steps::tick();
            let field = c.extras.row_fields[at as usize];
            let now = field_repr(&c.g, node.b, node.arity(), field);
            let first = types.len();
            match now.kind {
                RowFieldKind::Present if now.first.0 != NONE => types.push(now.first),
                RowFieldKind::Present | RowFieldKind::Absent => {}
                RowFieldKind::Either { .. } => {
                    field_types(&c.g, node.b, node.arity(), field, types);
                }
            }
            tags.push(Tag {
                name: field.name,
                kind: now.kind,
                types: first..types.len(),
            });
        }
        closed = row.closed;
        more = c.g.repr(c.g.lists[(node.b + row.more) as usize]);
        node = c.g.nodes[more.0 as usize];
    }
    tags.sort_by_key(|tag| tag.name);
    (tags, closed, more)
}

/// Whether the row that ends in `rest`, a representative, ends in a variable, a type or
/// nothing: all but a universal variable. O(1).
fn ends(c: &Checker, rest: Ty) -> bool {
    let rest = c.g.nodes[rest.0 as usize];
    c.is_nil(rest) || rest.head & EXTENDED == 0 && matches!(rest.tag(), VAR | CONSTR)
}

/// Whether a type of the unit or a value has a `@deprecated`, with a reason or not.
/// O(1) and a search of those without.
pub(super) fn says_deprecated(scopes: &Scopes, binder: Binder) -> bool {
    binder.0 != NONE
        && (scopes.binders.used[binder.0 as usize] & DEPRECATED != 0
            || scopes.quiet_deprecations.binary_search(&binder).is_ok())
}

/// Each constructor of the type is used (`Env.mark_constructor_used`); nothing asks for
/// those of another unit. 1 step each.
fn mark(tables: &mut Tables<'_>, shape: &Shape, usage: u8) {
    let Members::Own(first) = shape.source else {
        return;
    };
    for at in 0..shape.members.len() as u32 {
        #[cfg(test)]
        super::steps::tick();
        tables.scopes.mark(Binder(first + at), usage);
    }
}

impl Declarations {
    /// Forget the unit. O(1) a pool. The pattern names every field.
    pub fn reset(&mut self) {
        let Declarations {
            differences,
            have,
            want,
            roots,
            aligned,
            constructors,
            left,
            right,
        } = self;
        differences.clear();
        have.clear();
        want.clear();
        roots.clear();
        aligned.clear();
        constructors.clear();
        left.clear();
        right.clear();
    }

    /// Whether type `have` is what declaration `declaration` of another
    /// unit asks for; `differences` says why not. `in_module`: its module is strengthened
    /// ([`Shape::strengthen`]). OCaml's order: each test only when
    /// those before it hold, the members with all their differences. The constructors
    /// of `have` are marked once both are variants (616-630).
    ///
    /// Cost: [`Shape::read`] and [`Shape::translate`], one `Checker::equal` for the fields together and one a
    /// constructor, each with the parameters. When the fields differ in a type, one
    /// more a field with those before it that agree (n * n, as OCaml).
    pub fn include(
        &mut self,
        tables: &mut Tables<'_>,
        have: Have,
        in_module: bool,
        origin: Origin,
        declaration: u32,
    ) -> Result<bool, Stop> {
        self.reset();
        self.read_have(tables, have)?;
        if in_module {
            self.have.strengthen(tables.c);
        }
        let segment = tables.scopes.units[origin.unit as usize].segment.clone();
        self.want
            .translate(tables, &mut self.roots, origin, &segment, declaration)?;
        self.compare(tables, NONE, Direction::Include)
    }

    /// [`Declarations::include`] the other way: whether the wanted declaration is what
    /// type `have` asks for, and its cost, while the rows of the types say what the wanted
    /// declarations do ([`ForeignTypes::restate`](super::foreign::ForeignTypes::restate)).
    /// When `have` states something about its values
    /// at run time and the wanted one, a variant or record, does not, it declines.
    pub fn reverse(
        &mut self,
        tables: &mut Tables<'_>,
        have: Have,
        in_module: bool,
        origin: Origin,
        declaration: u32,
    ) -> Result<bool, Stop> {
        self.reset();
        self.read_have(tables, have)?;
        if let Have::Own { type_index } = have {
            self.have.shape = tables.decls.shape(type_index).clone();
        }
        let own = self.have.own;
        std::mem::swap(&mut self.have, &mut self.want);
        let segment = tables.scopes.units[origin.unit as usize].segment.clone();
        self.have
            .translate(tables, &mut self.roots, origin, &segment, declaration)?;
        self.have.own = own;
        let manifest = self.have.manifest;
        if in_module {
            self.have.strengthen(tables.c);
        }
        self.compare(tables, NONE, Direction::Reverse { manifest })
    }

    /// The declaration `have` into [`Declarations::have`].
    fn read_have(&mut self, tables: &mut Tables<'_>, have: Have) -> Result<(), Stop> {
        match have {
            Have::Own { type_index } => self.have.read(tables, type_index),
            Have::Import {
                type_index,
                origin,
                declaration,
                item,
            } => {
                let segment = tables.scopes.units[origin.unit as usize].segment.clone();
                self.have
                    .translate(tables, &mut self.roots, origin, &segment, declaration)?;
                self.have.own = type_index;
                self.have.source = Members::Import(item);
            }
        }
        Ok(())
    }

    /// `check_coherence` (compiler/ml/typedecl.ml:901-926): whether type `own` of the
    /// unit, with members and a manifest, is what the type at the head of that manifest
    /// is, over the same parameters. The head is as it is written: an abbreviation of a
    /// type with members has none. `Difference::Manifest` stands for a manifest that
    /// is no type constructor, too. The constructors of `own` are used, those of the
    /// other as by an inclusion. Warning 3 is at the declaration, and names `own` and
    /// its members.
    ///
    /// OCaml puts the other type in place of `own` in its members first. Here `own`
    /// expands to that type, so they are equal as they are.
    ///
    /// Cost: [`Declarations::include`]. (R6f)
    pub fn reexport(&mut self, tables: &mut Tables<'_>, own: u32) -> Result<bool, Stop> {
        self.reset();
        self.want.read(tables, own);
        let c = &mut *tables.c;
        let head = c.g.repr(self.want.manifest);
        let node = c.g.nodes[head.0 as usize];
        if node.tag() != CONSTR {
            self.differences.push(Difference::Manifest);
            return Ok(false);
        }
        self.left.extend_from_slice(arguments(c, head));
        if self.left.len() != self.want.arity {
            self.differences.push(Difference::Arity);
            return Ok(false);
        }
        if !c.equal(false, &self.left, self.want.params()) {
            self.differences.push(Difference::Constraint);
            return Ok(false);
        }
        // What an alias of a module of the unit names is equal to what is declared there.
        let have = tables.st.foreign.own.declared(node.a);
        let loc = tables.decls.rows[own as usize].loc;
        let [binder, _] = tables.decls.uses.binders[own as usize];
        let foreign = &tables.st.foreign.rows;
        let deprecated = if tables.decls.row_of(have).kind != NOT_LOCAL {
            self.have.read(tables, have);
            let [other, _] = tables.decls.uses.binders[have as usize];
            says_deprecated(tables.scopes, Binder(other))
        } else if let Ok(at) = foreign.binary_search_by_key(&have, |row| row.type_index) {
            let row = foreign[at];
            let segment = tables.scopes.units[row.unit as usize].segment.clone();
            let origin = Origin {
                unit: row.unit,
                instance: row.instance,
            };
            self.have
                .translate(tables, &mut self.roots, origin, &segment, row.declaration)?;
            let details = segment.signature.type_details[row.declaration as usize];
            is_deprecated(&segment, details.attributes)
        } else {
            // A predefined type without constructors.
            self.differences.push(Difference::Kind);
            return Ok(false);
        };
        if deprecated && !says_deprecated(tables.scopes, Binder(binder)) {
            let kind = WarningKind::DeprecatedInclusion;
            tables.scopes.warn(kind, loc, binder, 0);
        }
        self.compare(tables, loc, Direction::Repeat)
    }

    /// Whether the exception `have` has the arguments of row `extension` of `segment`, a
    /// unit's. The unit has none with a stated result; two of other units that both have one
    /// decline. 1 step, the translation of the arguments and one `Checker::equal`, and of an
    /// inline record what `Declarations::records` takes.
    pub fn exception(
        &mut self,
        tables: &mut Tables<'_>,
        have: HaveException<'_>,
        origin: Origin,
        segment: &Segment,
        extension: u32,
    ) -> Result<bool, Stop> {
        #[cfg(test)]
        super::steps::tick();
        self.reset();
        let pools = &segment.signature;
        let wanted = pools.extensions[extension as usize];
        let inline = match have {
            HaveException::Own(have) => {
                if wanted.result != NONE {
                    return Ok(false);
                }
                let member = tables.decls.members[have as usize];
                let inline = member.flags & MEMBER_INLINE != 0;
                match inline {
                    true => self.have.read_fields(tables.decls, tables.c, have, 0),
                    false => self
                        .left
                        .extend_from_slice(&tables.decls.types[member.types()]),
                }
                inline
            }
            HaveException::Import {
                origin,
                segment,
                extension,
            } => {
                let pools = &segment.signature;
                let own = pools.extensions[extension as usize];
                if !own.exception {
                    return Err(Stop::Declined(Declined::ExtensibleType));
                }
                match (own.result != NONE, wanted.result != NONE) {
                    (false, false) => {}
                    (true, true) => return Err(Stop::Declined(Declined::GadtMatch)),
                    _ => return Ok(false),
                }
                let own = pools.constructor_arguments[own.arguments as usize];
                match own {
                    ConstructorArgumentsRow::Tuple(own) => {
                        self.roots.extend(own.start..own.start + own.len);
                    }
                    ConstructorArgumentsRow::Record(labels) => {
                        let (have, roots) = (&mut self.have, &mut self.roots);
                        have.translate_fields(tables, roots, segment, labels, [0, 0]);
                    }
                }
                self.have.roots(tables, origin, &self.roots)?;
                self.roots.clear();
                let inline = matches!(own, ConstructorArgumentsRow::Record(_));
                if !inline {
                    self.left.extend_from_slice(&self.have.types);
                }
                inline
            }
        };
        let roots = match pools.constructor_arguments[wanted.arguments as usize] {
            ConstructorArgumentsRow::Record(labels) if inline => {
                let (want, roots) = (&mut self.want, &mut self.roots);
                want.translate_fields(tables, roots, segment, labels, [0, 0]);
                self.want.roots(tables, origin, &self.roots)?;
                self.records(tables, self.have.record(0), self.want.record(0));
                return Ok(self.differences.is_empty());
            }
            ConstructorArgumentsRow::Tuple(roots) if !inline => roots,
            _ => return Ok(false),
        };
        if roots.len as usize != self.left.len() {
            return Ok(false);
        }
        self.roots.extend(roots.start..roots.start + roots.len);
        self.want.roots(tables, origin, &self.roots)?;
        self.right.extend_from_slice(&self.want.types);
        Ok(self.equal(tables))
    }

    /// Whether `have` is what `want` asks for, with the differences. Warning 3 of the
    /// constructors is at `loc`; with [`Direction::Repeat`] those of `want` are used.
    fn compare(
        &mut self,
        tables: &mut Tables<'_>,
        loc: u32,
        direction: Direction,
    ) -> Result<bool, Stop> {
        let difference = self.difference(tables, loc, direction)?;
        self.differences.extend(difference);
        Ok(self.differences.is_empty())
    }

    /// The first difference that is no member's; those of members are pushed.
    fn difference(
        &mut self,
        tables: &mut Tables<'_>,
        loc: u32,
        direction: Direction,
    ) -> Result<Option<Difference>, Stop> {
        let (have, want) = (&self.have, &self.want);
        let arity = have.arity;
        if arity != want.arity {
            return Ok(Some(Difference::Arity));
        }
        let (private, want_private) = (have.private(), want.private());
        let (own_kind, wanted_kind) = (have.kind, want.kind);
        let wanted_abstract = wanted_kind == ABSTRACT;
        let opaque = wanted_abstract && want.manifest.0 == NONE;
        // `private_flags` (includecore.ml:69-74).
        if private && !want_private && !opaque && !(wanted_abstract && own_kind != ABSTRACT) {
            return Ok(Some(Difference::Privacy));
        }
        if let Some(difference) = self.manifests(tables, direction) {
            return Ok(Some(difference));
        }
        let (have, want) = (&self.have, &self.want);
        // `compare_runtime_annotations`: what the unit's type is at run time.
        if want.shape != ValueShape::Unstated && want.shape != have.shape {
            // Reversed, what the unit's type states is not what is wanted.
            let own = match (direction, have.kind) {
                (Direction::Include | Direction::Repeat, _) => {
                    own_type(&mut tables.c.g, have.own, have.params())
                }
                (Direction::Reverse { manifest }, ABSTRACT) => manifest,
                (Direction::Reverse { .. }, _) => return Err(Stop::Declined(Declined::ModuleType)),
            };
            let mut annot = Annot {
                c: &mut *tables.c,
                scopes: &mut *tables.scopes,
                arena: tables.arena,
                st: &mut *tables.st,
                units: &mut *tables.units,
            };
            let same = match own {
                // Nothing is seen of an abstract type.
                Ty(NONE) => want.shape == ValueShape::NeverUndefined,
                own => tables.decls.has_shape(&mut annot, own, &want.shape)?,
            };
            if !same {
                return Ok(Some(match want.shape {
                    ValueShape::NeverUndefined => Difference::NotUndefined,
                    _ => Difference::RuntimeAnnotation,
                }));
            }
        }
        if have.unboxed != want.unboxed && !wanted_abstract {
            return Ok(Some(Difference::Unboxed));
        }
        // An abstract type of the interface has no tag, and does not hide one
        // (compiler/ml/includecore.ml:601-618).
        if have.tag_name != want.tag_name {
            return Ok(Some(Difference::TagName));
        }
        match (own_kind, wanted_kind) {
            (_, ABSTRACT) => {}
            (VARIANT, VARIANT) => {
                let usage = match private || !want_private {
                    true => POSITIVE,
                    false => PRIVATIZE,
                };
                mark(tables, have, usage);
                if direction == Direction::Repeat {
                    mark(tables, want, POSITIVE);
                }
                self.variants(tables, loc);
            }
            (RECORD, RECORD) => {
                let array = (have.flags ^ want.flags) & RECORD_ARRAY != 0;
                self.parameters();
                let all = |shape: &Shape| 0..shape.members.len() as u32;
                self.records(tables, all(&self.have), all(&self.want));
                if self.differences.is_empty() && array {
                    return Ok(Some(Difference::RecordRepresentation));
                }
            }
            _ => return Ok(Some(Difference::Kind)),
        }
        if !self.differences.is_empty() {
            return Ok(None);
        }
        let (have, want) = (&self.have, &self.want);
        if opaque && have.flags & IMMEDIATE == 0 && want.flags & IMMEDIATE != 0 {
            return Ok(Some(Difference::Immediate));
        }
        if !opaque && !private || arity == 0 {
            return Ok(None);
        }
        let c = &mut *tables.c;
        let agree = want
            .params()
            .iter()
            .zip(have.variances.iter().zip(&want.variances))
            .all(|(&parameter, (&v1, &v2))| {
                let may = MAY_POS | MAY_NEG;
                if opaque || want_private {
                    let lower = POS | NEG | INV | INJECTIVE;
                    v1 & may & !v2 == 0 && v2 & lower & !v1 == 0
                } else {
                    let parameter = c.g.repr(parameter);
                    c.g.nodes[parameter.0 as usize].tag() == VAR || v1 & may == v2 & may
                }
            });
        Ok((!agree).then_some(Difference::Variance))
    }

    /// `equal env true (params1 @ left) (params2 @ right)`, of what stands in `left` and
    /// `right` after the parameters.
    fn equal(&self, tables: &mut Tables<'_>) -> bool {
        tables.c.equal(true, &self.left, &self.right)
    }

    /// The parameters of both in `left` and `right`, nothing after them. 1 step a
    /// parameter.
    fn parameters(&mut self) {
        self.left.clear();
        self.right.clear();
        self.left.extend_from_slice(self.have.params());
        self.right.extend_from_slice(self.want.params());
    }

    /// The parameters and the manifests (includecore.ml:568-586).
    fn manifests(&mut self, tables: &mut Tables<'_>, direction: Direction) -> Option<Difference> {
        let (have, manifest) = (self.have.manifest, self.want.manifest);
        self.parameters();
        if manifest.0 == NONE || have.0 == NONE {
            if !self.equal(tables) {
                return Some(Difference::Constraint);
            }
            // The type a re-export repeats is the head of its manifest, over the same
            // parameters.
            if manifest.0 == NONE || self.have.own == NONE {
                return None;
            }
            let itself = own_type(&mut tables.c.g, self.have.own, &self.right);
            let same = tables.c.equal(false, &[itself], &[manifest]);
            return (!same).then_some(Difference::Manifest);
        }
        // `check_super` (156-166): against a private manifest, that of the unit is
        // expanded until the two are equal, through private types too.
        if let Some(same) = self.private_row(tables, have, manifest, direction) {
            return (!same).then_some(Difference::Manifest);
        }
        self.right.push(manifest);
        self.left.push(have);
        loop {
            #[cfg(test)]
            super::steps::tick();
            if self.equal(tables) {
                return None;
            }
            let c = &mut *tables.c;
            let last = self.left.last_mut().expect("the manifest");
            let next = match self.want.private() {
                true => c
                    .expand_head(*last, ExpandMode::Safe)
                    .and_then(|head| c.expand_once(head, ExpandMode::Opt)),
                false => Ok(Ty(NONE)),
            };
            match next {
                Ok(next) if next.0 != NONE => *last = next,
                _ => return Some(Difference::Manifest),
            }
        }
    }

    /// `type_manifest` (88-155) against a private row, one that ends in the `t#row` of
    /// a type of the structure: whether `have` has what `want` says of it. `None`: no
    /// such pair. The parameters stand in `left` and `right`, and stay there when the
    /// answer is `None`.
    ///
    /// Cost: three expansions, a call of `Checker::equal`, 1 step a tag or field and
    /// their sort.
    fn private_row(
        &mut self,
        tables: &mut Tables<'_>,
        have: Ty,
        want: Ty,
        direction: Direction,
    ) -> Option<bool> {
        let c = &mut *tables.c;
        let left = c.expand_head(have, ExpandMode::Safe).ok()?;
        let right = c.expand_head(want, ExpandMode::Safe).ok()?;
        let more = c.row_rest(right)?;
        let end = c.g.nodes[more.0 as usize];
        if end.tag() != CONSTR {
            return None;
        }
        // Reversed it is the `t#row` itself, when the declaration writes its row out: a name
        // of another private row is no such pair (`is_absrow`, 78-85).
        let reversed = matches!(direction, Direction::Reverse { .. }) && c.row_rest(want).is_some();
        if !reversed {
            let row = c.expand_head(more, ExpandMode::Safe).ok()?;
            c.row_rest(row)?;
        }
        let nodes = [left, right].map(|ty| {
            let ty = c.g.repr(ty);
            c.g.nodes[ty.0 as usize]
        });
        let variants = nodes.map(|node| c.is_variant(node));
        let objects = nodes.map(|node| c.field_descriptor(node) == ExtraDescriptor::Object);
        if variants != [true; 2] && objects != [true; 2] {
            return None;
        }
        // OCaml asks first whether `have` is what the row ends in (92, 131). It is: that is
        // the `t` whose own manifest `have` is, or it itself. The parameters are compared
        // with the tags and the fields.
        Some(match variants[0] {
            true => self.private_variant(tables, nodes),
            false => self.private_object(tables, nodes),
        })
    }

    /// The tags of two variants of [`Declarations::private_row`] (94-129).
    fn private_variant(&mut self, tables: &mut Tables<'_>, [have, want]: [Node; 2]) -> bool {
        let c = &mut *tables.c;
        let mut types = Vec::new();
        let (tags1, closed1, more) = tags_of(c, have, &mut types);
        let (tags2, closed2, _) = tags_of(c, want, &mut types);
        if !ends(c, more) {
            return false;
        }
        let (mut at, mut paired) = (0, 0);
        for tag in &tags2 {
            #[cfg(test)]
            super::steps::tick();
            while tags1.get(at).is_some_and(|have| have.name < tag.name) {
                at += 1;
            }
            let Some(have) = tags1.get(at).filter(|have| have.name == tag.name) else {
                if tag.kind == RowFieldKind::Present {
                    return false;
                }
                continue;
            };
            let (left, right) = (&types[have.types.clone()], &types[tag.types.clone()]);
            let same_number = left.len() == right.len();
            let agree = match (have.kind, tag.kind) {
                (RowFieldKind::Absent, RowFieldKind::Present) => false,
                (RowFieldKind::Absent, _) => continue,
                (RowFieldKind::Present, RowFieldKind::Present) => same_number,
                (RowFieldKind::Present, RowFieldKind::Either { constant, .. }) => {
                    constant == left.is_empty() && same_number
                }
                (
                    RowFieldKind::Either { constant: c1, .. },
                    RowFieldKind::Either { constant: c2, .. },
                ) => c1 == c2 && same_number,
                (_, RowFieldKind::Absent) | (RowFieldKind::Either { .. }, _) => false,
            };
            if !agree {
                return false;
            }
            paired += 1;
            self.left.extend_from_slice(left);
            self.right.extend_from_slice(right);
        }
        // What only the structure's has fits an open row, or is absent.
        let kept = tags1.iter().filter(|tag| tag.kind != RowFieldKind::Absent);
        (!closed2 || closed1 && kept.count() == paired) && self.equal(tables)
    }

    /// The fields of two objects of [`Declarations::private_row`] (130-155): each one
    /// wanted is there, and can be written when that is wanted.
    fn private_object(&mut self, tables: &mut Tables<'_>, [have, want]: [Node; 2]) -> bool {
        let c = &mut *tables.c;
        let (mut owned, mut asked) = (Vec::new(), Vec::new());
        c.flatten_fields(c.g.lists[want.b as usize], &mut asked);
        let rest = c.flatten_fields(c.g.lists[have.b as usize], &mut owned);
        if !ends(c, rest) {
            return false;
        }
        let mutable = |field: u32| cell_mutable(&c.g, cell_repr(&c.g, c.cell_of(Ty(field))));
        // Both are sorted by the text of their names.
        let mut owned = owned.iter();
        for field in &asked {
            #[cfg(test)]
            super::steps::tick();
            let Some(own) = owned.find(|own| own.name == field.name) else {
                return false;
            };
            if mutable(field.at) && !mutable(own.at) {
                return false;
            }
            self.left.push(own.ty);
            self.right.push(field.ty);
        }
        self.equal(tables)
    }

    /// `compare_variants` and `compare_constructors`. `first_tag` is the wanted
    /// type's first row of `runtime_constructors`.
    fn variants(&mut self, tables: &mut Tables<'_>, loc: u32) {
        let all = |shape: &Shape| 0..shape.members.len() as u32;
        let ranges = [all(&self.have), all(&self.want)];
        let reordered = align(
            &self.have.members,
            &self.want.members,
            ranges,
            &mut self.aligned,
        );
        std::mem::swap(&mut self.aligned, &mut self.constructors);
        for at in 0..self.constructors.len() {
            let Aligned::Both { have, want } = self.constructors[at] else {
                self.unpaired(self.constructors[at]);
                continue;
            };
            let member = self.have.members[have as usize];
            let wanted = self.want.members[want as usize];
            let says = MEMBER_WARNS | MEMBER_WARNS_QUIETLY;
            if member.flags & says != 0 && wanted.flags & says == 0 {
                // Both have the name; a type that a re-export repeats may have no binder.
                let (a, b) = match (self.have.source, self.want.source) {
                    (Members::Own(first), _) => (first + have, 0),
                    (Members::Import(item), _) => (item.0, have + 1),
                    (Members::Unnamed, Members::Own(first)) => (first + want, 0),
                    (Members::Unnamed, _) => unreachable!("one of them has a name"),
                };
                let kind = WarningKind::DeprecatedInclusion;
                tables.scopes.warn(kind, loc, a, b);
            }
            let number = |member: MemberRow| member.flags >> MEMBER_ARGS_SHIFT;
            let inline = [member, wanted].map(|member| member.flags & MEMBER_INLINE != 0);
            let difference = if !self.results(tables, member, wanted) || inline[0] != inline[1] {
                Some(Difference::MemberType { have })
            } else if inline[0] {
                let first = self.differences.len();
                self.records(tables, self.have.record(have), self.want.record(want));
                let len = (self.differences.len() - first) as u32;
                if len != 0 {
                    let record = Difference::ConstructorRecord { have, len };
                    self.differences.insert(first, record);
                    None
                } else if !self.same_case(tables.scopes, have, want) {
                    Some(Difference::ConstructorTag { have })
                } else {
                    None
                }
            } else if number(member) != number(wanted) {
                Some(Difference::ConstructorArity { have })
            } else {
                self.both(have, want);
                if !self.equal(tables) {
                    Some(Difference::MemberType { have })
                } else if !self.same_case(tables.scopes, have, want) {
                    Some(Difference::ConstructorTag { have })
                } else {
                    None
                }
            };
            self.differences.extend(difference);
        }
        if reordered {
            self.differences.push(Difference::Order);
        }
    }

    /// Whether two constructors of one name are the same at run time
    /// (`compare_constructors`, 443-470). O(1) and their texts.
    fn same_case(&self, scopes: &Scopes, have: u32, want: u32) -> bool {
        if self.have.cases.is_empty() && self.want.cases.is_empty() {
            return true;
        }
        let ((left, left_block), (right, right_block)) =
            (self.have.case(scopes, have), self.want.case(scopes, want));
        match (left_block, right_block) {
            (None, None) => left == right,
            // One that nothing is known of is the only one with an argument.
            (Some(left), Some(right)) => left == right || right == BlockType::Unknown,
            (None, Some(_)) | (Some(_), None) => true,
        }
    }

    /// What the arguments of a constructor are compared with in `left` and `right`
    /// (`compare_constructors`, 427-437): the parameters of both, or the results when both
    /// state one, which are compared first. `false`: they differ, or one states none.
    fn results(&mut self, tables: &mut Tables<'_>, have: MemberRow, want: MemberRow) -> bool {
        match (have.stated(), want.stated()) {
            (None, None) => {
                self.parameters();
                true
            }
            (Some(have), Some(want)) => {
                self.left.clear();
                self.right.clear();
                self.left.push(self.have.types[have]);
                self.right.push(self.want.types[want]);
                self.equal(tables)
            }
            _ => false,
        }
    }

    /// The types of a member of each in `left` and `right`.
    fn both(&mut self, have: u32, want: u32) {
        self.left.extend_from_slice(self.have.types_of(have));
        self.right.extend_from_slice(self.want.types_of(want));
    }

    /// The type of a label of each in `left` and `right`.
    fn both_labels(&mut self, have: u32, want: u32) {
        let [left, right] = [(&self.have, have), (&self.want, want)]
            .map(|(shape, at)| shape.types[shape.labels()[at as usize].types().start]);
        self.left.push(left);
        self.right.push(right);
    }

    /// `compare_records` of the labels `have` and `want`, with what their types are
    /// compared with in `left` and `right`.
    fn records(&mut self, tables: &mut Tables<'_>, have: Range<u32>, want: Range<u32>) {
        self.aligned.clear();
        let first = [have.start, want.start];
        let reordered = align(
            self.have.labels(),
            self.want.labels(),
            [have, want],
            &mut self.aligned,
        );
        let arity = self.left.len();
        for at in 0..self.aligned.len() {
            if let Aligned::Both { have, want } = self.aligned[at] {
                self.both_labels(first[0] + have, first[1] + want);
            }
        }
        let together = self.equal(tables);
        self.left.truncate(arity);
        self.right.truncate(arity);
        for at in 0..self.aligned.len() {
            let Aligned::Both { have, want } = self.aligned[at] else {
                self.unpaired(self.aligned[at]);
                continue;
            };
            let [own, other] = [first[0] + have, first[1] + want];
            let row = self.have.labels()[own as usize];
            let differs = row.flags ^ self.want.labels()[other as usize].flags;
            if differs & MEMBER_MUTABLE != 0 {
                self.differences.push(Difference::Mutable { have });
            }
            let optional = differs & MEMBER_OPTIONAL != 0;
            if optional {
                self.differences.push(Difference::Optional { have });
            }
            if self.have.names[own as usize] != self.want.names[other as usize] {
                self.differences.push(Difference::RuntimeName { have });
            }
            if together {
                continue;
            }
            // With the fields before it that agree.
            self.both_labels(own, other);
            if !self.equal(tables) {
                self.left.pop();
                self.right.pop();
                // The type of an optional field is an option, which is said already.
                if !optional {
                    self.differences.push(Difference::MemberType { have });
                }
            }
        }
        if reordered {
            self.differences.push(Difference::Order);
        }
    }

    /// The difference of a member that has none of its name on the other side.
    fn unpaired(&mut self, alone: Aligned) {
        self.differences.push(match alone {
            Aligned::Renamed { have, want } => Difference::Renamed { have, want },
            Aligned::OnlyHave { have } => Difference::OnlyHave { have },
            Aligned::OnlyWanted { want } => Difference::OnlyWanted { want },
            Aligned::Both { .. } => unreachable!("a pair"),
        });
    }
}

/// `align` (includecore.ml:377-385): the members of both ranges lined up
/// in `aligned`, by their positions in these,
/// and whether those that both have are in another order. 1 step a member; the
/// tables are made only when some name differs.
fn align(
    own: &[MemberRow],
    wanted: &[MemberRow],
    [have, want]: [Range<u32>; 2],
    aligned: &mut Vec<Aligned>,
) -> bool {
    let own = &own[have.start as usize..have.end as usize];
    let wanted = &wanted[want.start as usize..want.end as usize];
    let in_place = own.len() == wanted.len()
        && own.iter().zip(wanted).all(|(have, want)| {
            #[cfg(test)]
            super::steps::tick();
            have.name == want.name
        });
    if in_place {
        let pairs = (0..own.len() as u32).map(|at| Aligned::Both { have: at, want: at });
        aligned.extend(pairs);
        return false;
    }
    align_by_name(own, wanted, aligned)
}

/// `align_by_name` (includecore.ml:314-374). The entries the other side lacks fall
/// into gaps, each after a member both have, or at the start. A gap with as many
/// of them on each side holds renamings, in order. 4 steps a member.
#[cold]
fn align_by_name(own: &[MemberRow], wanted: &[MemberRow], aligned: &mut Vec<Aligned>) -> bool {
    let table = |names: &mut dyn Iterator<Item = Name>| -> HashMap<u32, u32> {
        names
            .enumerate()
            .map(|(at, name)| {
                #[cfg(test)]
                super::steps::tick();
                (name.0, at as u32)
            })
            .collect()
    };
    let in_have = table(&mut own.iter().map(|member| member.name));
    let in_want = table(&mut wanted.iter().map(|member| member.name));
    // By the name before the gap, the members in it.
    let gaps = |names: &mut dyn Iterator<Item = Name>, other: &HashMap<u32, u32>| {
        let mut found: HashMap<u32, Vec<u32>> = HashMap::new();
        let mut gap = NONE;
        for (at, name) in names.enumerate() {
            #[cfg(test)]
            super::steps::tick();
            match other.contains_key(&name.0) {
                true => gap = name.0,
                false => found.entry(gap).or_default().push(at as u32),
            }
        }
        found
    };
    let have_gaps = gaps(&mut own.iter().map(|member| member.name), &in_want);
    let want_gaps = gaps(&mut wanted.iter().map(|member| member.name), &in_have);
    // By wanted member, the one it renames; by member of the unit, whether it is.
    let mut renames = vec![NONE; wanted.len()];
    let mut renamed = vec![false; own.len()];
    for (gap, want) in &want_gaps {
        let Some(have) = have_gaps.get(gap).filter(|have| have.len() == want.len()) else {
            continue;
        };
        for (&have, &want) in have.iter().zip(want) {
            renames[want as usize] = have;
            renamed[have as usize] = true;
        }
    }
    let (mut last, mut reordered) = (0, false);
    for (want, member) in wanted.iter().enumerate() {
        let want = want as u32;
        aligned.push(match in_have.get(&member.name.0) {
            Some(&have) => {
                reordered |= have < last;
                last = have;
                Aligned::Both { have, want }
            }
            None => match renames[want as usize] {
                NONE => Aligned::OnlyWanted { want },
                have => Aligned::Renamed { have, want },
            },
        });
    }
    for (have, member) in own.iter().enumerate() {
        if !in_want.contains_key(&member.name.0) && !renamed[have] {
            aligned.push(Aligned::OnlyHave { have: have as u32 });
        }
    }
    reordered
}
