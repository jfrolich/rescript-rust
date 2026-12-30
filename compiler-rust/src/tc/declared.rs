//! What two declarations say of a coercion between their types (compiler/ml/ctype.ml:
//! 3707-4062, `Variant_coercion`, `Record_coercion`): asked by `Checker::subtype`, which
//! then walks the types this answers. CHECKER_REWRITE 10.25, decisions 197 to 200. (R6e)

use super::decl::{
    Decls, MEMBER_INLINE, MEMBER_MUTABLE, MEMBER_OPTIONAL, MemberRow, RECORD, RECORD_ARRAY,
    VARIANT, predefined_index,
};
use super::expand::ExpandMode;
use super::graph::{CONSTR, NONE, Node, Ty};
use super::members::Run;
use super::name_table::Name;
use super::scope::{Scopes, UnitSource};
use super::segment::{
    EXTENDED, ExtraDescriptor, RecordRepresentationRow, RowFieldKind, RuntimeConstructorRow,
};
use super::unify::Checker;
use super::walk::typetexp::{Annot, AnnotState};
use super::{Stop, same_declaration};
use crate::ocaml_float::float_of_string;
use crate::parse_arena::ParseArena;
use crate::types::typecore::is_valid_hash_number;
use crate::types::variant_runtime::{
    Configuration, ConstructorCase, LiteralTag, same_literal_value,
};

const STRING: u32 = predefined_index("string");
const INT: u32 = predefined_index("int");
const FLOAT: u32 = predefined_index("float");
const BIGINT: u32 = predefined_index("bigint");
const UNKNOWN: u32 = predefined_index("unknown");

/// Why two declarations refuse a coercion (`subtype_context`, compiler/ml/ctype.ml):
/// what the message says is read of the two types again.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    IntoPrivate,
    /// A primitive to a variant that is not `@unboxed`, or has no case for all of them.
    NotUnboxed,
    NotCovered,
    /// A variant to a primitive: a constructor is something else at run time.
    Representation,
    Configuration,
    ConstructorCount,
    /// Of two records, or of the inline records of one constructor.
    Fields,
    RecordArray,
    Kinds,
}

/// A refusal and the two types it is of, a primitive or a declaration: 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Context {
    pub why: Why,
    pub left: u32,
    pub right: u32,
}

/// The answer for one pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    /// No declaration decides it.
    Unasked,
    Coerces,
    Refused(Option<Context>),
    /// When the pairs of types do: those of the fields of two records.
    Fields,
    /// The same for the arguments of the constructors of two variants, of which no
    /// constraint may be left.
    Arguments,
}

/// Who knows the declarations a coercion meets.
pub trait Declarations {
    /// Of `left` and `right`, representatives of which `right` is a constructor, in the
    /// order of OCaml's arms after those of abbreviations. The pairs go to `pairs`.
    fn coerces(&mut self, c: &mut Checker, left: Ty, right: Ty, pairs: &mut Vec<[Ty; 2]>)
    -> Answer;
}

/// A checker without declarations, for the tests of the kernel.
#[cfg(test)]
pub struct NoDeclarations;

#[cfg(test)]
impl Declarations for NoDeclarations {
    fn coerces(&mut self, _: &mut Checker, _: Ty, _: Ty, _: &mut Vec<[Ty; 2]>) -> Answer {
        Answer::Unasked
    }
}

/// Which member of a declaration has a name: a row a name, valid when its first word is
/// the generation. Kept from one coercion to the next.
#[derive(Default)]
pub struct Places {
    rows: Vec<[u32; 2]>,
    generation: u32,
}

impl Places {
    /// No name has a place. O(names) the first time a unit has more, else O(1).
    fn start(&mut self, names: u32) {
        if self.generation == u32::MAX {
            self.rows.clear();
            self.generation = 0;
        }
        self.generation += 1;
        if self.rows.len() < names as usize {
            self.rows.resize(names as usize, [0, 0]);
        }
    }
    fn set(&mut self, name: Name, place: u32) {
        self.rows[name.0 as usize] = [self.generation, place];
    }
    /// O(1). A name interned since [`Places::start`] has none.
    fn get(&self, name: Name) -> Option<u32> {
        let [generation, place] = *self.rows.get(name.0 as usize)?;
        (generation == self.generation).then_some(place)
    }
}

/// What a walk knows, without its checker.
pub struct Known<'a> {
    pub decls: &'a mut Decls,
    pub scopes: &'a mut Scopes,
    pub st: &'a mut AnnotState,
    pub units: &'a mut dyn UnitSource,
    pub arena: &'a ParseArena,
    pub places: &'a mut Places,
    /// A type of another unit this checker does not have: the coercion has no answer.
    pub stopped: Option<Stop>,
}

/// How the values of a record are represented.
#[derive(PartialEq, Eq)]
enum Shape {
    Object,
    Array,
    Unboxed,
}

fn is_bool_or_unit(owner: u32) -> bool {
    owner == predefined_index("bool") || owner == predefined_index("unit")
}

/// `can_coerce_primitive`.
fn is_primitive(type_index: u32) -> bool {
    [STRING, INT, FLOAT, BIGINT].contains(&type_index)
}

/// Whether the node is a constructor without arguments.
fn is_bare(node: Node) -> bool {
    node.head & EXTENDED == 0 && node.tag() == CONSTR && node.arity() == 0
}

impl Declarations for Known<'_> {
    /// Cost: two walks along the expansions of the types, then O(1), 2 steps a member of
    /// both declarations, or 1 a tag of a row.
    fn coerces(
        &mut self,
        c: &mut Checker,
        left: Ty,
        right: Ty,
        pairs: &mut Vec<[Ty; 2]>,
    ) -> Answer {
        match self.answer(c, left, right, pairs) {
            Ok(answer) => answer,
            Err(stop) => {
                self.stopped.get_or_insert(stop);
                Answer::Refused(None)
            }
        }
    }
}

impl Known<'_> {
    fn answer(
        &mut self,
        c: &mut Checker,
        left: Ty,
        right: Ty,
        pairs: &mut Vec<[Ty; 2]>,
    ) -> Result<Answer, Stop> {
        let from = c.concrete(left).map(|found| found.declaration);
        let to = c.concrete(right).map(|found| found.declaration);
        let (d1, d2) = (c.g.nodes[left.0 as usize], c.g.nodes[right.0 as usize]);
        let refused = |why, left, right| Ok(Answer::Refused(Some(Context { why, left, right })));
        // One declaration on both sides is answered by the variance of its parameters.
        debug_assert!(from.is_none() || from != to);
        // 3707, `coerces_into_private_type`.
        if let Some(to) = to {
            let run = self.run(c, to);
            if run.private && matches!(run.kind, RECORD | VARIANT) {
                return refused(Why::IntoPrivate, from.unwrap_or(NONE), to);
            }
        }
        if c.is_variant(d1) {
            return self.of_tags(c, left, right, to);
        }
        if !is_bare(d1) || !is_bare(d2) {
            return Ok(Answer::Unasked);
        }
        if (d1.a, d2.a) == (INT, FLOAT) {
            return Ok(Answer::Coerces);
        }
        // 3725-3768.
        if is_primitive(d1.a)
            && let Some(to) = self.declared_variant(c, to)
        {
            return match () {
                () if !self.is_unboxed(c, to) => refused(Why::NotUnboxed, d1.a, to),
                () if !self.covers(c, to, d1.a)? => refused(Why::NotCovered, d1.a, to),
                () => Ok(Answer::Coerces),
            };
        }
        // 3769-3800.
        if is_primitive(d2.a)
            && let Some(from) = self.declared_variant(c, from)
        {
            return match self.is_represented(c, from, d2.a)? {
                true => Ok(Answer::Coerces),
                false => refused(Why::Representation, from, d2.a),
            };
        }
        let (Some(from), Some(to)) = (from, to) else {
            return Ok(Answer::Refused(None));
        };
        if is_bool_or_unit(from) || is_bool_or_unit(to) {
            return Ok(Answer::Refused(None));
        }
        match (self.run(c, from).kind, self.run(c, to).kind) {
            (VARIANT, VARIANT) => self.variants(c, from, to, pairs),
            (RECORD, RECORD) => {
                let (shape, wanted) = (self.shape(c, from), self.shape(c, to));
                if shape != wanted {
                    return match shape == Shape::Unboxed || wanted == Shape::Unboxed {
                        true => Ok(Answer::Refused(None)),
                        false => refused(Why::RecordArray, from, to),
                    };
                }
                match self.fields(c, from, to, pairs)? {
                    true => Ok(Answer::Fields),
                    false => refused(Why::Fields, from, to),
                }
            }
            _ => refused(Why::Kinds, from, to),
        }
    }

    fn annot<'b>(&'b mut self, c: &'b mut Checker) -> (&'b mut Decls, Annot<'b>) {
        let annot = Annot {
            c,
            scopes: &mut *self.scopes,
            arena: self.arena,
            st: &mut *self.st,
            units: &mut *self.units,
        };
        (&mut *self.decls, annot)
    }

    fn run(&mut self, c: &mut Checker, owner: u32) -> Run {
        let (decls, annot) = self.annot(c);
        decls.members_of(&annot, owner)
    }

    /// `Decls::member_at`: the row of a member, and the place it has.
    fn member(
        &mut self,
        c: &mut Checker,
        owner: u32,
        position: u32,
    ) -> Result<(u32, MemberRow), Stop> {
        #[cfg(test)]
        super::steps::tick();
        let (decls, mut annot) = self.annot(c);
        let at = decls.member_at(&mut annot, owner, position)?;
        Ok((at, decls.members[at as usize]))
    }

    /// `can_try_coerce_variant_to_primitive`: the type when it is a variant, and not
    /// `bool` or `unit`. It has no parameters: abbreviations are expanded before, so it
    /// is the head of a type without arguments. O(1).
    fn declared_variant(&mut self, c: &mut Checker, owner: Option<u32>) -> Option<u32> {
        owner.filter(|&owner| !is_bool_or_unit(owner) && self.run(c, owner).kind == VARIANT)
    }

    /// `runtime_configuration` (compiler/ml/variant_coercion.ml): that of the layout,
    /// where a `@tag` is not kept when no constructor has an argument
    /// (`Decls::configuration` says what is written). O(1) and a binary search.
    fn configuration(&mut self, c: &mut Checker, owner: u32) -> Configuration {
        let run = self.run(c, owner);
        if run.row != NONE {
            let row = self.st.foreign.rows[run.row as usize];
            let segment = &*self.scopes.units[row.unit as usize].segment;
            let details = segment.signature.type_details[row.declaration as usize];
            let layout = segment.signature.layouts[details.representation as usize];
            return Configuration {
                unboxed: run.unboxed || layout.unboxed,
                tag_name: (layout.tag_name != NONE)
                    .then(|| segment.text(layout.tag_name).to_owned()),
            };
        }
        match self
            .decls
            .representation(self.st.foreign.own.declared(owner))
        {
            Some(row) => {
                let layout = row.layout.as_ref();
                Configuration {
                    unboxed: row.unboxed || layout.is_some_and(|layout| layout.unboxed),
                    tag_name: layout.and_then(|layout| layout.matching_facts.tag_name.clone()),
                }
            }
            None => Configuration {
                // The one predefined type that is (compiler/ml/predef.ml:365).
                unboxed: owner == UNKNOWN,
                tag_name: None,
            },
        }
    }

    fn is_unboxed(&mut self, c: &mut Checker, owner: u32) -> bool {
        self.configuration(c, owner).unboxed
    }

    /// The type index of the one argument of a constructor when that is a type without
    /// arguments; `Some(NONE)` when it is anything else. `None` of a constructor without
    /// exactly one argument, and of one with an inline record. O(1).
    fn payload(&self, c: &mut Checker, member: MemberRow) -> Option<u32> {
        let types = member.types();
        if types.len() != 1 || member.flags & MEMBER_INLINE != 0 {
            return None;
        }
        let ty = c.g.repr(self.decls.types[types.start]);
        let node = c.g.nodes[ty.0 as usize];
        Some(if is_bare(node) { node.a } else { NONE })
    }

    /// Whether the one argument of a constructor is a type constructor. O(1).
    fn is_constr(&self, c: &mut Checker, member: MemberRow) -> bool {
        let ty = c.g.repr(self.decls.types[member.types().start]);
        c.g.nodes[ty.0 as usize].tag() == CONSTR
    }

    /// `variant_has_case_covering_type`: a constructor whose argument is `primitive`.
    fn covers(&mut self, c: &mut Checker, owner: u32, primitive: u32) -> Result<bool, Stop> {
        for position in 0..self.run(c, owner).len {
            let (_, member) = self.member(c, owner, position)?;
            if self.payload(c, member) == Some(primitive) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `cd_runtime_tag`: what `@as` states of the constructor `member`. Two binary
    /// searches.
    fn stated_tag(&mut self, c: &mut Checker, member: u32) -> Option<LiteralTag> {
        let (decls, annot) = self.annot(c);
        decls.given(&annot, member).1
    }

    /// `variant_has_same_runtime_representation_as_target`: whether every constructor is
    /// a value of `target` at run time.
    fn is_represented(&mut self, c: &mut Checker, owner: u32, target: u32) -> Result<bool, Stop> {
        let unboxed = self.is_unboxed(c, owner);
        for position in 0..self.run(c, owner).len {
            let (at, member) = self.member(c, owner, position)?;
            // An inline record is one argument, and no payload (`Known::payload`).
            let same = if member.types().is_empty() {
                target
                    == match self.stated_tag(c, at) {
                        None | Some(LiteralTag::String(_)) => STRING,
                        Some(LiteralTag::Int(_)) => INT,
                        Some(LiteralTag::Float(_)) => FLOAT,
                        Some(LiteralTag::BigInt(_)) => BIGINT,
                        Some(LiteralTag::Bool(_) | LiteralTag::Null | LiteralTag::Undefined) => {
                            NONE
                        }
                    }
            } else {
                // Not `int`: the case of an unboxed variant is any number.
                unboxed && target != INT && self.payload(c, member) == Some(target)
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `Variant_runtime.constructor_tag`: the literal of a constructor, `None` for its
    /// name. O(1), a binary search and the text.
    fn literal(&mut self, c: &mut Checker, owner: u32, position: u32) -> Option<LiteralTag> {
        let run = self.run(c, owner);
        if run.row != NONE {
            let row = self.st.foreign.rows[run.row as usize];
            let segment = &*self.scopes.units[row.unit as usize].segment;
            let case = &segment.cases(row.declaration)[position as usize];
            let (RuntimeConstructorRow::Constant { literal, .. }
            | RuntimeConstructorRow::Tagged { literal, .. }
            | RuntimeConstructorRow::Untagged { literal, .. }) = *case;
            return (!same_declaration::is_plain(segment, case)).then(|| segment.literal(literal));
        }
        let owner = self.st.foreign.own.declared(owner);
        let case = &self.decls.layout(owner)?.constructors[position as usize];
        Some(match case {
            ConstructorCase::Constant(tag) => tag.literal.clone(),
            ConstructorCase::Block(block) => block.tag().literal.clone(),
        })
    }

    /// Two variants (3805-3950). A constructor of `from` is the one of `to` with its
    /// name; whether its arguments coerce is left to the walk.
    fn variants(
        &mut self,
        c: &mut Checker,
        from: u32,
        to: u32,
        pairs: &mut Vec<[Ty; 2]>,
    ) -> Result<Answer, Stop> {
        let context = |why| {
            Some(Context {
                why,
                left: from,
                right: to,
            })
        };
        if self.configuration(c, from) != self.configuration(c, to) {
            return Ok(Answer::Refused(context(Why::Configuration)));
        }
        let (own, wanted) = (self.run(c, from).len, self.run(c, to).len);
        if own > wanted {
            return Ok(Answer::Refused(context(Why::ConstructorCount)));
        }
        let mut names = Vec::with_capacity(wanted as usize);
        for position in 0..wanted {
            names.push(self.member(c, to, position)?.1.name);
        }
        let mut places = Vec::with_capacity(own as usize);
        self.places.start(self.scopes.names.len());
        for (position, &name) in names.iter().enumerate() {
            self.places.set(name, position as u32);
        }
        for position in 0..own {
            let (at, member) = self.member(c, from, position)?;
            places.push((at, member, self.places.get(member.name)));
        }
        let mut same = true;
        for (position, (at, member, place)) in (0..own).zip(places) {
            let Some(place) = place else {
                same = false;
                continue;
            };
            let (other_at, other) = self.member(c, to, place)?;
            let inline = [member, other].map(|member| member.flags & MEMBER_INLINE != 0);
            if inline[0] != inline[1]
                || !self.same_literal(c, member.name, (from, position), (to, place))
            {
                same = false;
            } else if inline[0] {
                let left = self.decls.inline_type(&c.g, at);
                let right = self.decls.inline_type(&c.g, other_at);
                if !self.fields(c, left, right, pairs)? {
                    // The first one that says why is told, not the first that fails.
                    let why = Why::Fields;
                    return Ok(Answer::Refused(Some(Context { why, left, right })));
                }
            } else if member.types().len() != other.types().len() {
                same = false;
            } else {
                let types = &self.decls.types;
                let both = member.types().zip(other.types());
                pairs.extend(both.map(|(left, right)| [types[left], types[right]]));
            }
        }
        Ok(match same {
            true => Answer::Arguments,
            false => Answer::Refused(None),
        })
    }

    /// `variant_representation_matches` of two constructors with one name.
    fn same_literal(
        &mut self,
        c: &mut Checker,
        name: Name,
        left: (u32, u32),
        right: (u32, u32),
    ) -> bool {
        let left = self.literal(c, left.0, left.1);
        let right = self.literal(c, right.0, right.1);
        if left.is_none() && right.is_none() {
            return true;
        }
        let plain = || LiteralTag::String(self.scopes.names.text(name).to_owned());
        same_literal_value(&left.unwrap_or_else(plain), &right.unwrap_or_else(plain))
    }

    fn shape(&mut self, c: &mut Checker, owner: u32) -> Shape {
        let run = self.run(c, owner);
        if run.unboxed {
            return Shape::Unboxed;
        }
        let array = if run.row != NONE {
            let row = self.st.foreign.rows[run.row as usize];
            let pools = &self.scopes.units[row.unit as usize].segment.signature;
            let details = pools.type_details[row.declaration as usize];
            pools.record_representations[details.representation as usize]
                == RecordRepresentationRow::Array
        } else {
            let owner = self.st.foreign.own.declared(owner);
            self.decls.rows[owner as usize].flags & RECORD_ARRAY != 0
        };
        match array {
            true => Shape::Array,
            false => Shape::Object,
        }
    }

    /// `check_record_fields` (compiler/ml/record_coercion.ml:17-60): each field of `to`
    /// is one of `from`, optional when that is and of its name at run time, and not
    /// mutable when that is not. `false` when one is not. The pairs are in OCaml's order,
    /// the last field first; one that is mutable in both is asked both ways.
    fn fields(
        &mut self,
        c: &mut Checker,
        from: u32,
        to: u32,
        pairs: &mut Vec<[Ty; 2]>,
    ) -> Result<bool, Stop> {
        let mut own = Vec::new();
        for position in 0..self.run(c, from).len {
            own.push(self.member(c, from, position)?);
        }
        let mut wanted = Vec::new();
        for position in 0..self.run(c, to).len {
            wanted.push(self.member(c, to, position)?);
        }
        self.places.start(self.scopes.names.len());
        // A spread can give an inline record a name twice; the first is found.
        for (position, (_, member)) in own.iter().enumerate().rev() {
            self.places.set(member.name, position as u32);
        }
        for (position, &(at, member)) in wanted.iter().enumerate().rev() {
            let Some(place) = self.places.get(member.name) else {
                return Ok(false);
            };
            let (own_at, field) = own[place as usize];
            let mutable = [field, member].map(|field| field.flags & MEMBER_MUTABLE != 0);
            if (field.flags ^ member.flags) & MEMBER_OPTIONAL != 0 || mutable == [false, true] {
                return Ok(false);
            }
            let name = self.runtime_name(c, from, place, own_at);
            if name != self.runtime_name(c, to, position as u32, at) {
                return Ok(false);
            }
            let [left, right] = [field, member].map(|field| self.decls.types[field.types().start]);
            pairs.push([left, right]);
            if mutable == [true, true] {
                pairs.push([right, left]);
            }
        }
        Ok(true)
    }

    /// `Record_runtime.declaration_name` of the label `member`, the one of `owner` at
    /// `position`. O(1) and two binary searches.
    fn runtime_name(&mut self, c: &mut Checker, owner: u32, position: u32, member: u32) -> Name {
        let run = self.run(c, owner);
        let (decls, annot) = self.annot(c);
        let published = if run.row != NONE {
            let row = annot.st.foreign.rows[run.row as usize];
            let segment = &*annot.scopes.units[row.unit as usize].segment;
            let first = segment.type_declarations[row.declaration as usize].members;
            Some((row.unit, segment.members[(first + position) as usize].args))
        } else {
            decls
                .constructor_of(owner)
                .and_then(|constructor| decls.published_labels(&annot, constructor))
                .map(|[unit, first]| (unit, first + position))
        };
        let Some((unit, label)) = published else {
            // The copy an alias has of a label of the unit does not say it.
            return match annot.st.foreign.own.row(owner) {
                Some(own) => {
                    let first = decls.rows[own.declared as usize].members;
                    decls.runtime_name(first + position)
                }
                None => decls.runtime_name(member),
            };
        };
        let Scopes { names, units, .. } = &mut *annot.scopes;
        let segment = &*units[unit as usize].segment;
        match segment.signature.labels[label as usize].runtime_name {
            NONE => decls.members[member as usize].name,
            text => names.intern(segment.text(text)),
        }
    }

    /// A polymorphic variant to a declared one (4039-4061), to `int` or to `string`
    /// (4062, compiler/core/matching_polyfill.ml:29-49). Both read a tag as the row was
    /// written with it, and not what it has been unified with since.
    ///
    /// Cost: 1 step a tag, and for a declared one 1 a constructor.
    fn of_tags(
        &mut self,
        c: &mut Checker,
        left: Ty,
        right: Ty,
        to: Option<u32>,
    ) -> Result<Answer, Stop> {
        let bare = is_bare(c.g.nodes[right.0 as usize]);
        let mut node = c.g.nodes[left.0 as usize];
        let mut tags = Vec::new();
        let (mut closed, mut constant, mut absent) = (false, true, false);
        let mut first = true;
        while node.head & EXTENDED != 0
            && let ExtraDescriptor::Variant(row) = c.extras.descriptors[node.a as usize]
        {
            let row = c.extras.variants[row as usize];
            for at in row.fields.start..row.fields.start + row.fields.len {
                #[cfg(test)]
                super::steps::tick();
                let field = c.extras.row_fields[at as usize];
                match field.kind {
                    RowFieldKind::Present if field.types.len == 0 => {}
                    RowFieldKind::Absent => absent = true,
                    RowFieldKind::Present | RowFieldKind::Either { .. } => constant = false,
                }
                tags.push(Name(field.name));
            }
            closed = row.closed;
            // The first of these arms reads the outermost row alone.
            if first
                && closed
                && bare
                && let Some(to) = to
                && !is_bool_or_unit(to)
                && self.run(c, to).kind == VARIANT
            {
                return Ok(match constant && !absent && self.has_tags(c, &tags, to)? {
                    true => Answer::Coerces,
                    false => Answer::Refused(None),
                });
            }
            first = false;
            let more = c.g.repr(c.g.lists[(node.b + row.more) as usize]);
            node = c.g.nodes[more.0 as usize];
        }
        if !closed || !constant || tags.is_empty() {
            return Ok(Answer::Unasked);
        }
        let names = &self.scopes.names;
        let numbers = tags
            .iter()
            .filter(|&&tag| is_valid_hash_number(names.text(tag)))
            .count();
        let base = match numbers {
            0 => STRING,
            _ if numbers == tags.len() => INT,
            _ => return Ok(Answer::Unasked),
        };
        // `Typeopt.is_base_type`.
        let head = c.expand_head(right, ExpandMode::Opt).unwrap_or(right);
        let head = c.g.repr(head);
        let head = c.g.nodes[head.0 as usize];
        Ok(match is_bare(head) && head.a == base {
            true => Answer::Coerces,
            false => Answer::Unasked,
        })
    }

    /// `can_coerce_polyvariant_to_variant`: whether each tag is a constructor of `to` as
    /// OCaml compares them, by their texts, and also one of its cases at run time, which
    /// OCaml does not ask (CHECKER_DEPARTURES.md, Y-1).
    ///
    /// Cost: O(constructors and tags), and in an unboxed variant one expansion a payload.
    fn has_tags(&mut self, c: &mut Checker, tags: &[Name], to: u32) -> Result<bool, Stop> {
        let unboxed = self.is_unboxed(c, to);
        let mut cases = Cases::default();
        // Whether a case holds a `string`, which any text is to OCaml.
        let mut any = false;
        let mut names = Vec::new();
        for position in 0..self.run(c, to).len {
            let (at, member) = self.member(c, to, position)?;
            let tag = self.stated_tag(c, at);
            match &tag {
                Some(LiteralTag::String(text)) => names.push(self.scopes.names.intern(text)),
                Some(_) => {}
                None => match self.payload(c, member) {
                    Some(STRING) if unboxed => any = true,
                    // Any other type constructor is no string, whatever its name.
                    Some(_) if unboxed && self.is_constr(c, member) => {}
                    _ => names.push(member.name),
                },
            }
            if member.types().is_empty() {
                cases.constant(self.scopes, tag, member.name);
            } else if unboxed && self.payload(c, member).is_some() {
                cases.payload(c, self.decls.types[member.types().start]);
            }
        }
        Ok((any || self.holds(&names, tags, |_| false))
            && self.holds(&cases.names, tags, |number| match number {
                true => cases.numbers,
                false => cases.texts,
            }))
    }

    /// Whether each of `tags` is one of `names`, or `other` says so of a number or of a
    /// text. O(both).
    fn holds(&mut self, names: &[Name], tags: &[Name], other: impl Fn(bool) -> bool) -> bool {
        self.places.start(self.scopes.names.len());
        for &name in names {
            self.places.set(name, 0);
        }
        let is_number = |tag| is_valid_hash_number(self.scopes.names.text(tag));
        tags.iter()
            .all(|&tag| self.places.get(tag).is_some() || other(is_number(tag)))
    }
}

/// The values of a variant that a tag without a payload can be. A tag with the name of a
/// number is that number, and any other is its name.
#[derive(Default)]
struct Cases {
    /// The tags that a constructor without a payload is.
    names: Vec<Name>,
    /// A payload holds every text, or every number.
    texts: bool,
    numbers: bool,
}

impl Cases {
    /// A constructor without a payload. O(its text).
    fn constant(&mut self, scopes: &mut Scopes, tag: Option<LiteralTag>, name: Name) {
        // Two literals are one number as `LiteralTag::value_key` says.
        let number = match tag {
            None => {
                if !is_valid_hash_number(scopes.names.text(name)) {
                    self.names.push(name);
                }
                return;
            }
            Some(LiteralTag::Int(value)) => Some(f64::from(value as i32)),
            Some(LiteralTag::Float(text)) => float_of_string(&text),
            Some(LiteralTag::String(text)) => {
                if !is_valid_hash_number(&text) {
                    self.names.push(scopes.names.intern(&text));
                }
                return;
            }
            Some(
                LiteralTag::BigInt(_)
                | LiteralTag::Bool(_)
                | LiteralTag::Null
                | LiteralTag::Undefined,
            ) => return,
        };
        if let Some(number) = number
            && number.fract() == 0.
            && (0. ..=f64::from(i32::MAX)).contains(&number)
        {
            let text = (number as i32).to_string();
            self.names.push(scopes.names.intern(&text));
        }
    }

    /// The one argument of a constructor of an unboxed variant. Its type is expanded as far
    /// as it is public: any other type does not say that the value is one of its own. One
    /// `Checker::expand_head`.
    fn payload(&mut self, c: &mut Checker, ty: Ty) {
        let head = c.expand_head(ty, ExpandMode::Safe).unwrap_or(ty);
        let head = c.g.repr(head);
        let head = c.g.nodes[head.0 as usize];
        if head.tag() != CONSTR {
            return;
        }
        self.texts |= head.a == STRING || head.a == UNKNOWN;
        self.numbers |= [INT, FLOAT, UNKNOWN].contains(&head.a);
    }
}
