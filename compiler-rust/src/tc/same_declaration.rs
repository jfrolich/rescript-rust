//! Inclusion between two type declarations (`Includecore.type_declarations`,
//! compiler/ml/includecore.ml:562-706; CHECKER_REWRITE.md 10.27, decision 267).
//!
//! The parameters, the manifest and the members of the wanted declaration are roots
//! of one published template and are translated in one session, so its members
//! share its parameters, as `Ctype.equal` needs (PR#7378).
//!
//! What a declaration of the unit cannot have yet is not asked of it: the scan
//! declines a runtime attribute, an inline record, `..` and a
//! private type that is no row (`unit::unbuilt`). The wanted one can have each of them.

use std::collections::HashMap;

use super::decl::{
    ABSTRACT, IMMEDIATE, MEMBER_ARGS_SHIFT, MEMBER_MUTABLE, MEMBER_OPTIONAL, MEMBER_WARNS,
    MEMBER_WARNS_QUIETLY, MemberRow, NOT_LOCAL, PRIVATE, RECORD, RECORD_ARRAY, VARIANT, own_type,
};
use super::decl_properties::{INJECTIVE, INV, NEG, POS};
use super::expand::{ExpandMode, MAY_NEG, MAY_POS};
use super::foreign::{Origin, is_deprecated};
use super::graph::{CONSTR, NONE, Node, Ty, VAR};
use super::include::Tables;
use super::name_table::Name;
use super::rows::{cell_mutable, cell_repr, field_repr, field_types};
use super::scope::{Binder, POSITIVE, PRIVATIZE, WarningKind};
use super::segment::{
    ConstructorArgumentsRow, ConstructorRow, DECL_IMMEDIATE, DECL_PRIVATE, DECL_UNBOXED,
    DeclarationKind, EXTENDED, ExtraDescriptor, LiteralRow, RecordRepresentationRow, RowFieldKind,
    RuntimeConstructorRow, Segment, ShapeRow, TypeDecl,
};
use super::unify::Checker;
use super::{Declined, Stop};

/// One way in which two declarations differ (`type_mismatch`), in the order OCaml
/// reports them. `have` and `want` are positions of members.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Difference {
    Arity,
    Privacy,
    Constraint,
    Manifest,
    /// The wanted one is `@unboxed`.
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

/// The differences found by the last comparison, and its scratch.
#[derive(Default)]
pub struct Declarations {
    pub differences: Vec<Difference>,
    /// The wanted parameters, manifest and member types, translated.
    wanted: Vec<Ty>,
    /// The rows of `SignaturePools::roots` they are translated from.
    roots: Vec<u32>,
    /// By wanted member: its name, and its first type in `wanted`.
    members: Vec<(Name, u32)>,
    aligned: Vec<Aligned>,
    /// The two lists of a call of `Checker::equal`.
    left: Vec<Ty>,
    right: Vec<Ty>,
}

/// The wanted declaration while it is compared.
#[derive(Clone, Copy)]
struct Want<'a> {
    segment: &'a Segment,
    decl: TypeDecl,
    declaration: u32,
}

impl Want<'_> {
    fn private(self) -> bool {
        self.decl.flags & DECL_PRIVATE != 0
    }

    /// O(1).
    fn constructor(self, position: u32) -> ConstructorRow {
        let member = self.segment.members[(self.decl.members + position) as usize];
        self.segment.signature.constructors[member.args as usize]
    }

    /// The roots of the arguments of a constructor, or `None` when it has an inline
    /// record: no constructor of the unit does. O(1).
    fn arguments(self, position: u32) -> Option<std::ops::Range<u32>> {
        let pools = &self.segment.signature;
        let constructor = self.constructor(position);
        match pools.constructor_arguments[constructor.arguments as usize] {
            ConstructorArgumentsRow::Tuple(roots) => Some(roots.start..roots.start + roots.len),
            _ => None,
        }
    }

    /// The root of the result a constructor states, or `NONE`. O(1).
    fn stated(self, position: u32) -> u32 {
        self.constructor(position).result
    }

    /// Whether the literal of the constructor at `position` is its name, which is
    /// that of one without `@as`. O(1) and the name.
    fn plain_tag(self, first: u32, position: u32) -> bool {
        let pools = &self.segment.signature;
        let member = self.segment.members[(self.decl.members + position) as usize];
        let literal = match pools.runtime_constructors[(first + position) as usize] {
            RuntimeConstructorRow::Constant { literal, .. }
            | RuntimeConstructorRow::Tagged { literal, .. } => literal,
            RuntimeConstructorRow::Untagged { .. } => return true,
        };
        match pools.literals[literal as usize] {
            LiteralRow::String(text) => self.segment.text(text) == self.segment.text(member.name),
            _ => false,
        }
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

impl Declarations {
    /// Forget the unit. O(1) a pool. The pattern names every field.
    pub fn reset(&mut self) {
        let Declarations {
            differences,
            wanted,
            roots,
            members,
            aligned,
            left,
            right,
        } = self;
        differences.clear();
        wanted.clear();
        roots.clear();
        members.clear();
        aligned.clear();
        left.clear();
        right.clear();
    }

    /// Whether type `have` of the unit is what declaration `declaration` of another
    /// unit asks for; `differences` says why not. OCaml's order: each test only when
    /// those before it hold, the members with all their differences. The constructors
    /// of `have` are marked once both are variants (616-630).
    ///
    /// Cost: 1 step a wanted member and one name interned, the translation of the
    /// wanted types, one `Checker::equal` for the fields together and one a
    /// constructor, each with the parameters. When the fields differ in a type, one
    /// more a field with those before it that agree (n * n, as OCaml).
    pub fn include(
        &mut self,
        tables: &mut Tables<'_>,
        have: u32,
        origin: Origin,
        declaration: u32,
    ) -> Result<bool, Stop> {
        self.reset();
        let segment = tables.scopes.units[origin.unit as usize].segment.clone();
        let want = Want {
            segment: &segment,
            decl: segment.type_declarations[declaration as usize],
            declaration,
        };
        let difference = self.compare(tables, have, origin, want)?;
        self.differences.extend(difference);
        Ok(self.differences.is_empty())
    }

    /// Whether the exception `have`, a row of `Decls::members`, has the arguments of row
    /// `extension` of `segment`, a unit's. The unit has none with an inline record or a
    /// stated result. 1 step, the translation of the arguments and one `Checker::equal`.
    pub fn exception(
        &mut self,
        tables: &mut Tables<'_>,
        have: u32,
        origin: Origin,
        segment: &Segment,
        extension: u32,
    ) -> Result<bool, Stop> {
        #[cfg(test)]
        super::steps::tick();
        self.reset();
        let pools = &segment.signature;
        let wanted = pools.extensions[extension as usize];
        let member = tables.decls.members[have as usize];
        let ConstructorArgumentsRow::Tuple(roots) =
            pools.constructor_arguments[wanted.arguments as usize]
        else {
            return Ok(false);
        };
        if wanted.result != NONE || roots.len != member.flags >> MEMBER_ARGS_SHIFT {
            return Ok(false);
        }
        self.roots.extend(roots.start..roots.start + roots.len);
        self.foreign_roots(tables, origin)?;
        self.left
            .extend_from_slice(&tables.decls.types[member.types()]);
        self.right.extend_from_slice(&self.wanted);
        Ok(self.equal(tables))
    }

    /// The first difference that is no member's; those of members are pushed.
    fn compare(
        &mut self,
        tables: &mut Tables<'_>,
        have: u32,
        origin: Origin,
        want: Want<'_>,
    ) -> Result<Option<Difference>, Stop> {
        let own = tables.decls.rows[have as usize];
        let arity = usize::from(own.arity);
        if own.arity != want.decl.arity {
            return Ok(Some(Difference::Arity));
        }
        let private = own.flags & PRIVATE != 0;
        let wanted_abstract = want.decl.kind == DeclarationKind::Abstract;
        // `private_flags` (includecore.ml:69-74).
        if private
            && !want.private()
            && !(wanted_abstract && (want.decl.manifest == NONE || own.kind != ABSTRACT))
        {
            return Ok(Some(Difference::Privacy));
        }
        self.translate(tables, origin, want)?;
        if let Some(difference) = self.manifests(tables, have, want) {
            return Ok(Some(difference));
        }
        let pools = &want.segment.signature;
        let details = pools.type_details[want.declaration as usize];
        // `compare_runtime_annotations`: what the unit's type is at run time.
        if pools.shapes[details.shape as usize] != ShapeRow::Unstated {
            return Err(Stop::Declined(Declined::RuntimeAnnotation));
        }
        let mut unboxed = want.decl.flags & DECL_UNBOXED != 0;
        let mut first_tag = NONE;
        if want.decl.kind == DeclarationKind::Variant {
            let layout = pools.layouts[details.representation as usize];
            unboxed |= layout.unboxed;
            first_tag = layout.constructors.start;
            if !unboxed && layout.tag_name != NONE {
                return Ok(Some(Difference::TagName));
            }
        }
        if unboxed && !wanted_abstract {
            return Ok(Some(Difference::Unboxed));
        }
        match (own.kind, want.decl.kind) {
            (_, DeclarationKind::Abstract) => {}
            (VARIANT, DeclarationKind::Variant) => {
                let usage = match private || !want.private() {
                    true => POSITIVE,
                    false => PRIVATIZE,
                };
                self.mark(tables, have, own.member_len, usage);
                self.variants(tables, have, want, first_tag);
            }
            (RECORD, DeclarationKind::Record) => {
                self.records(tables, have, want);
                let array = pools.record_representations[details.representation as usize]
                    == RecordRepresentationRow::Array;
                if self.differences.is_empty() && array != (own.flags & RECORD_ARRAY != 0) {
                    return Ok(Some(Difference::RecordRepresentation));
                }
            }
            _ => return Ok(Some(Difference::Kind)),
        }
        if !self.differences.is_empty() {
            return Ok(None);
        }
        let opaque = wanted_abstract && want.decl.manifest == NONE;
        if opaque && own.flags & IMMEDIATE == 0 && want.decl.flags & DECL_IMMEDIATE != 0 {
            return Ok(Some(Difference::Immediate));
        }
        if !opaque && !private || arity == 0 {
            return Ok(None);
        }
        let c = &mut *tables.c;
        let first = c.types.variances[have as usize] as usize;
        let have_variance = &c.types.occurs[first..first + arity];
        let want_variance = &pools.variance[want.decl.variance as usize..][..arity];
        let agree = self.wanted[..arity]
            .iter()
            .zip(have_variance.iter().zip(want_variance))
            .all(|(&parameter, (&v1, &v2))| {
                let may = MAY_POS | MAY_NEG;
                if opaque || want.private() {
                    let lower = POS | NEG | INV | INJECTIVE;
                    v1 & may & !v2 == 0 && v2 & lower & !v1 == 0
                } else {
                    let parameter = c.g.repr(parameter);
                    c.g.nodes[parameter.0 as usize].tag() == VAR || v1 & may == v2 & may
                }
            });
        Ok((!agree).then_some(Difference::Variance))
    }

    /// The wanted types in one session, in the order parameters, manifest, members.
    fn translate(
        &mut self,
        tables: &mut Tables<'_>,
        origin: Origin,
        want: Want<'_>,
    ) -> Result<(), Stop> {
        let (segment, decl) = (want.segment, want.decl);
        self.roots
            .extend(decl.params..decl.params + u32::from(decl.arity));
        if decl.manifest != NONE {
            self.roots.push(decl.manifest);
        }
        for at in 0..decl.member_len {
            #[cfg(test)]
            super::steps::tick();
            let member = segment.members[(decl.members + at) as usize];
            let name = tables.scopes.names.intern(segment.text(member.name));
            self.members.push((name, self.roots.len() as u32));
            match decl.kind {
                DeclarationKind::Record => self
                    .roots
                    .push(segment.signature.labels[member.args as usize].ty),
                DeclarationKind::Variant => {
                    // The stated result first, then the arguments.
                    let stated = Some(want.stated(at)).filter(|&root| root != NONE);
                    self.roots.extend(stated);
                    self.roots.extend(want.arguments(at).unwrap_or(0..0));
                }
                DeclarationKind::Abstract | DeclarationKind::Open => {
                    unreachable!("a type without members")
                }
            }
        }
        self.foreign_roots(tables, origin)
    }

    /// The types of `roots` in `wanted`, translated in one session.
    fn foreign_roots(&mut self, tables: &mut Tables<'_>, origin: Origin) -> Result<(), Stop> {
        tables
            .st
            .foreign
            .roots(
                tables.c,
                &mut tables.st.declared,
                tables.scopes,
                tables.units,
                origin,
                &self.roots,
                &mut self.wanted,
            )
            .map_err(Stop::Declined)
    }

    /// `equal env true (params1 @ left) (params2 @ right)`, of what stands in `left` and
    /// `right` after the parameters.
    fn equal(&self, tables: &mut Tables<'_>) -> bool {
        tables.c.equal(true, &self.left, &self.right)
    }

    /// The parameters of both in `left` and `right`, nothing after them. 1 step a
    /// parameter.
    fn parameters(&mut self, tables: &Tables<'_>, have: u32) {
        let own = tables.decls.rows[have as usize];
        self.left.clear();
        self.right.clear();
        if own.arity != 0 {
            let first = own.params as usize;
            let arity = usize::from(own.arity);
            self.left
                .extend_from_slice(&tables.decls.params[first..first + arity]);
            self.right.extend_from_slice(&self.wanted[..arity]);
        }
    }

    /// The parameters and the manifests (includecore.ml:568-586).
    fn manifests(
        &mut self,
        tables: &mut Tables<'_>,
        have: u32,
        want: Want<'_>,
    ) -> Option<Difference> {
        let own = tables.decls.rows[have as usize];
        self.parameters(tables, have);
        if want.decl.manifest == NONE || own.manifest.0 == NONE {
            if !self.equal(tables) {
                return Some(Difference::Constraint);
            }
            if want.decl.manifest == NONE {
                return None;
            }
            let manifest = self.wanted[usize::from(own.arity)];
            let itself = own_type(&mut tables.c.g, have, &self.right);
            let same = tables.c.equal(false, &[itself], &[manifest]);
            return (!same).then_some(Difference::Manifest);
        }
        // `check_super` (156-166): against a private manifest, that of the unit is
        // expanded until the two are equal, through private types too.
        let manifest = self.wanted[usize::from(own.arity)];
        if let Some(same) = self.private_row(tables, own.manifest, manifest) {
            return (!same).then_some(Difference::Manifest);
        }
        self.right.push(manifest);
        self.left.push(own.manifest);
        loop {
            #[cfg(test)]
            super::steps::tick();
            if self.equal(tables) {
                return None;
            }
            let c = &mut *tables.c;
            let last = self.left.last_mut().expect("the manifest");
            let next = match want.private() {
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
    /// Cost: three expansions, two calls of `Checker::equal`, 1 step a tag or field and
    /// their sort.
    fn private_row(&mut self, tables: &mut Tables<'_>, have: Ty, want: Ty) -> Option<bool> {
        let c = &mut *tables.c;
        let left = c.expand_head(have, ExpandMode::Safe).ok()?;
        let right = c.expand_head(want, ExpandMode::Safe).ok()?;
        let more = c.row_rest(right)?;
        let end = c.g.nodes[more.0 as usize];
        if end.tag() != CONSTR || tables.decls.row_of(end.a).kind == NOT_LOCAL {
            return None;
        }
        let row = c.expand_head(more, ExpandMode::Safe).ok()?;
        c.row_rest(row)?;
        let nodes = [left, right].map(|ty| {
            let ty = c.g.repr(ty);
            c.g.nodes[ty.0 as usize]
        });
        let variants = nodes.map(|node| c.is_variant(node));
        let objects = nodes.map(|node| c.field_descriptor(node) == ExtraDescriptor::Object);
        if variants != [true; 2] && objects != [true; 2] {
            return None;
        }
        self.left.push(have);
        self.right.push(more);
        let same = self.equal(tables);
        self.left.pop();
        self.right.pop();
        Some(
            same && match variants[0] {
                true => self.private_variant(tables, nodes),
                false => self.private_object(tables, nodes),
            },
        )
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

    /// Each constructor of the type is used (`Env.mark_constructor_used`). 1 step each.
    fn mark(&self, tables: &mut Tables<'_>, have: u32, members: u32, usage: u8) {
        let [_, first] = tables.decls.uses.binders[have as usize];
        for at in 0..members {
            #[cfg(test)]
            super::steps::tick();
            tables.scopes.mark(Binder(first + at), usage);
        }
    }

    /// `compare_variants` and `compare_constructors`. `first_tag` is the wanted
    /// type's first row of `runtime_constructors`.
    fn variants(&mut self, tables: &mut Tables<'_>, have: u32, want: Want<'_>, first_tag: u32) {
        let own = tables.decls.rows[have as usize];
        let type_index = have;
        let reordered = self.align(tables, own.members, own.member_len);
        for at in 0..self.aligned.len() {
            let Aligned::Both { have, want: other } = self.aligned[at] else {
                self.unpaired(at);
                continue;
            };
            let member = tables.decls.members[(own.members + have) as usize];
            if member.flags & (MEMBER_WARNS | MEMBER_WARNS_QUIETLY) != 0
                && !is_deprecated(want.segment, want.constructor(other).attributes)
            {
                let [_, first] = tables.decls.uses.binders[type_index as usize];
                let kind = WarningKind::DeprecatedInclusion;
                tables.scopes.warn(kind, NONE, first + have, 0);
            }
            let results = self.results(tables, type_index, member, want.stated(other), other);
            let difference = match want.arguments(other).filter(|_| results) {
                None => Some(Difference::MemberType { have }),
                Some(roots) if roots.len() as u32 != member.flags >> MEMBER_ARGS_SHIFT => {
                    Some(Difference::ConstructorArity { have })
                }
                Some(roots) => {
                    self.both(tables, member, other, roots.len());
                    if !self.equal(tables) {
                        Some(Difference::MemberType { have })
                    } else if !want.plain_tag(first_tag, other) {
                        Some(Difference::ConstructorTag { have })
                    } else {
                        None
                    }
                }
            };
            self.differences.extend(difference);
        }
        if reordered {
            self.differences.push(Difference::Order);
        }
    }

    /// What the arguments of a constructor are compared with in `left` and `right`
    /// (`compare_constructors`, 427-437): the parameters of both, or the results when both
    /// state one, which are compared first. `false`: they differ, or one states none.
    fn results(
        &mut self,
        tables: &mut Tables<'_>,
        type_index: u32,
        have: MemberRow,
        stated: u32,
        want: u32,
    ) -> bool {
        let Some(own) = have.stated() else {
            self.parameters(tables, type_index);
            return stated == NONE;
        };
        self.left.clear();
        self.right.clear();
        if stated == NONE {
            return false;
        }
        self.left.push(tables.decls.types[own]);
        let place = &mut self.members[want as usize].1;
        self.right.push(self.wanted[*place as usize]);
        // Its arguments follow it.
        *place += 1;
        self.equal(tables)
    }

    /// The types of a member of each in `left` and `right`.
    fn both(&mut self, tables: &Tables<'_>, have: MemberRow, want: u32, count: usize) {
        let first = self.members[want as usize].1 as usize;
        self.left
            .extend_from_slice(&tables.decls.types[have.types()]);
        self.right
            .extend_from_slice(&self.wanted[first..first + count]);
    }

    /// `compare_records`.
    fn records(&mut self, tables: &mut Tables<'_>, have: u32, want: Want<'_>) {
        let own = tables.decls.rows[have as usize];
        let reordered = self.align(tables, own.members, own.member_len);
        let member =
            |tables: &Tables<'_>, at: u32| tables.decls.members[(own.members + at) as usize];
        self.parameters(tables, have);
        let arity = self.left.len();
        for at in 0..self.aligned.len() {
            if let Aligned::Both { have, want } = self.aligned[at] {
                self.both(tables, member(tables, have), want, 1);
            }
        }
        let together = self.equal(tables);
        self.left.truncate(arity);
        self.right.truncate(arity);
        for at in 0..self.aligned.len() {
            let Aligned::Both { have, want: other } = self.aligned[at] else {
                self.unpaired(at);
                continue;
            };
            let row = member(tables, have);
            let published = want.segment.members[(want.decl.members + other) as usize];
            let label = want.segment.signature.labels[published.args as usize];
            if label.mutable != (row.flags & MEMBER_MUTABLE != 0) {
                self.differences.push(Difference::Mutable { have });
            }
            let optional = label.optional != (row.flags & MEMBER_OPTIONAL != 0);
            if optional {
                self.differences.push(Difference::Optional { have });
            }
            if label.runtime_name != NONE
                && want.segment.text(label.runtime_name) != want.segment.text(published.name)
            {
                self.differences.push(Difference::RuntimeName { have });
            }
            if together {
                continue;
            }
            // With the fields before it that agree.
            self.both(tables, row, other, 1);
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
    fn unpaired(&mut self, at: usize) {
        self.differences.push(match self.aligned[at] {
            Aligned::Renamed { have, want } => Difference::Renamed { have, want },
            Aligned::OnlyHave { have } => Difference::OnlyHave { have },
            Aligned::OnlyWanted { want } => Difference::OnlyWanted { want },
            Aligned::Both { .. } => unreachable!("a pair"),
        });
    }

    /// `align` (includecore.ml:377-385): the members of both lined up in `aligned`,
    /// and whether those that both have are in another order. 1 step a member; the
    /// tables are made only when some name differs.
    fn align(&mut self, tables: &Tables<'_>, first: u32, count: u32) -> bool {
        let own = &tables.decls.members[first as usize..(first + count) as usize];
        let in_place = own.len() == self.members.len()
            && own.iter().zip(&self.members).all(|(have, want)| {
                #[cfg(test)]
                super::steps::tick();
                have.name == want.0
            });
        if in_place {
            let pairs = (0..count).map(|at| Aligned::Both { have: at, want: at });
            self.aligned.extend(pairs);
            return false;
        }
        self.align_by_name(own)
    }

    /// `align_by_name` (includecore.ml:314-374). The entries the other side lacks fall
    /// into gaps, each after a member both have, or at the start. A gap with as many
    /// of them on each side holds renamings, in order. 4 steps a member.
    #[cold]
    fn align_by_name(&mut self, own: &[MemberRow]) -> bool {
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
        let in_want = table(&mut self.members.iter().map(|member| member.0));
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
        let want_gaps = gaps(&mut self.members.iter().map(|member| member.0), &in_have);
        // By wanted member, the one it renames; by member of the unit, whether it is.
        let mut renames = vec![NONE; self.members.len()];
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
        for (want, &(name, _)) in self.members.iter().enumerate() {
            let want = want as u32;
            self.aligned.push(match in_have.get(&name.0) {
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
                self.aligned.push(Aligned::OnlyHave { have: have as u32 });
            }
        }
        reordered
    }
}
