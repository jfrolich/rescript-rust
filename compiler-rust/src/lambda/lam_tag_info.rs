//! Tag info - Block tag information for variants and records.
//!
//! This module defines tag information used to describe the structure
//! of heap-allocated blocks (variants, records, tuples, etc.).

use crate::ident::Ident;
use crate::lambda::lam_compat::FieldRef;
use crate::parser::ast::MutableFlag;
use std::sync::Arc;

/// Block tag information
///
/// Describes the kind of block being created, which affects code generation.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum TagInfo {
    /// Constructor block (variant)
    Constructor(Box<ConstructorTag>),

    /// Inlined record (record inside a variant)
    RecordInlined(Box<RecordInlinedTag>),

    /// Tuple
    Tuple,

    /// Polymorphic variant
    PolyVar(String),

    /// Regular record
    Record(Box<RecordTag>),

    /// Module block
    Module(Vec<String>),

    /// Module export block
    ModuleExport(Vec<Ident>),

    /// Extension block
    Extension,

    /// Some value (option type)
    Some,

    /// Some value that is not nested
    SomeNotNested,

    /// Record extension block
    RecordExt {
        /// The extension's field names.
        fields: Vec<String>,
        /// Whether the block may be mutated.
        mutable_flag: MutableFlag,
    },
}

// The constructor and record payloads are boxed so `TagInfo` stays at 32
// bytes and `Primitive::Pmakeblock` does not size every primitive.

/// [`TagInfo::Constructor`] payload.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ConstructorTag {
    /// The constructor name.
    pub name: String,
    /// Number of non-constant constructors of the variant.
    pub num_nonconst: i32,
    /// Untagged scalar constructors are erased during typedtree
    /// translation; they cannot form Lambda or JavaScript blocks.
    pub runtime: Box<crate::types::TaggedBlock>,
}

/// [`TagInfo::RecordInlined`] payload.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct RecordInlinedTag {
    /// The constructor name.
    pub name: String,
    /// Number of non-constant constructors of the variant.
    pub num_nonconst: i32,
    /// `(name, optional)` per field.
    pub fields: Vec<(String, bool)>,
    /// Whether the block may be mutated.
    pub mutable_flag: MutableFlag,
    /// How the constructor's block is represented at runtime.
    pub runtime: Box<crate::types::VariantBlock>,
}

/// Where the fields of a block stand that holds only some fields of its
/// record type, an immutable one. A term names a field by a position in a type:
/// ask [`TagInfo::field_at`] for the element, do not index the block with it.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct SparseFields {
    /// The position in the type of each element of the block, ascending.
    pub positions: Vec<u32>,
    /// Every label of the type. OCaml's block lists them all, so two of its
    /// tags are equal only when these are.
    pub labels: Arc<LabelList>,
}

impl SparseFields {
    /// The number of fields of the record type. O(1).
    pub fn count(&self) -> usize {
        self.labels.labels.len()
    }

    /// The fields at `positions` of a type of `count` labels.
    #[cfg(test)]
    pub(crate) fn for_test(count: usize, positions: Vec<u32>) -> Self {
        let labels = (0..count).map(|at| (format!("l{at}"), true)).collect();
        Self { positions, labels: Arc::new(LabelList { labels, number: 1 }) }
    }
}

/// The labels of a record type. A unit makes one for all its types with the
/// same labels, however many blocks it builds of them, and so does one that is
/// read from a file for the functions it exports (`CmjExportLambdas`).
///
/// In a file each block has its list: the digest of an exported function, which
/// says whether another unit is compiled again, is made of the function alone.
/// A list takes the bytes of its names and two more per label.
#[derive(Debug, Clone, Eq, serde::Serialize, serde::Deserialize)]
pub struct LabelList {
    /// `(name in JavaScript, optional)` per label, in the order of the type.
    pub labels: Vec<(String, bool)>,
    /// The number of the list in the unit that made it, for the keys of its
    /// matches (`Lambda.make_key`). They are made before a function of another
    /// unit is inlined, so no block of another unit, a constant one neither, is
    /// in a key. The number says nothing in another unit: no comparison reads
    /// it, and it is not written to a file.
    #[serde(skip)]
    pub number: u32,
}

impl PartialEq for SparseFields {
    /// Cost: O(1) when both lists are one, as those of one unit are when they
    /// are equal, or when the counts differ; else one compare per label up to
    /// the first that differs. One compare per element of the block.
    fn eq(&self, other: &Self) -> bool {
        (Arc::ptr_eq(&self.labels, &other.labels) || self.labels == other.labels) && self.positions == other.positions
    }
}

impl PartialEq for LabelList {
    fn eq(&self, other: &Self) -> bool {
        self.labels == other.labels
    }
}

impl std::hash::Hash for LabelList {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.labels.hash(state);
    }
}

/// What a block holds for a field that a term names, see [`TagInfo::field_at`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldAt {
    /// The element of the block at this index.
    Written(usize),
    /// Nothing: a field of the type that is not written, `undefined`. OCaml's
    /// block has `None` there.
    NotWritten,
    /// No such field. The reader keeps the term as it is.
    Missing,
}

/// [`TagInfo::Record`] payload.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct RecordTag {
    /// `(name, optional)` per field.
    pub fields: Vec<(String, bool)>,
    /// Where `fields` stand in the record type when they are only some of its
    /// fields; `None` when `fields` is complete.
    pub sparse: Option<SparseFields>,
    /// Whether the block may be mutated.
    pub mutable_flag: MutableFlag,
    /// `RecordArray`: the fields are the elements of a JavaScript array.
    pub array: bool,
}

impl TagInfo {
    /// Label used by Lambda printers now that blocks carry no numeric tag.
    pub fn tag_label(&self) -> &str {
        match self {
            TagInfo::Constructor(c) => &c.name,
            TagInfo::RecordInlined(r) => &r.name,
            _ => "0",
        }
    }

    /// Get the mutable flag for this block type
    pub fn mutable_flag(&self) -> MutableFlag {
        match self {
            TagInfo::RecordInlined(r) => r.mutable_flag,
            TagInfo::Record(r) => r.mutable_flag,
            TagInfo::RecordExt { mutable_flag, .. } => *mutable_flag,
            TagInfo::Tuple
            | TagInfo::Constructor(_)
            | TagInfo::PolyVar(_)
            | TagInfo::Module(_)
            | TagInfo::ModuleExport(_)
            | TagInfo::Extension
            | TagInfo::Some
            | TagInfo::SomeNotNested => MutableFlag::Immutable,
        }
    }

    /// Create a ref tag info (mutable record with "contents" field)
    pub fn ref_tag() -> Self {
        TagInfo::Record(Box::new(RecordTag {
            fields: vec![("contents".to_string(), false)],
            sparse: None,
            mutable_flag: MutableFlag::Mutable,
            array: false,
        }))
    }

    /// Create a constructor tag info
    pub fn constructor(name: impl Into<String>, num_nonconst: i32) -> Self {
        let name = name.into();
        TagInfo::Constructor(Box::new(ConstructorTag {
            runtime: Box::new(crate::types::TaggedBlock {
                // ast_untagged_variants.ml `generated_tag`: a constructor
                // the compiler generates is represented by its name.
                tag: crate::types::VariantTag {
                    name: crate::name::Name::new(&name),
                    literal: crate::types::VariantLiteralTag::String(name.clone()),
                },
                tag_name: None,
            }),
            name,
            num_nonconst,
        }))
    }

    /// Create a tuple tag info
    pub fn tuple() -> Self {
        TagInfo::Tuple
    }

    /// Create a polyvar tag info
    pub fn poly_var(name: impl Into<String>) -> Self {
        TagInfo::PolyVar(name.into())
    }

    /// Create a record tag info
    pub fn record(fields: Vec<(String, bool)>, mutable_flag: MutableFlag) -> Self {
        TagInfo::Record(Box::new(RecordTag {
            fields,
            sparse: None,
            mutable_flag,
            array: false,
        }))
    }

    /// Which fields a block holds that has only some fields of its record
    /// type; `None` for any other block. O(1).
    pub fn sparse(&self) -> Option<&SparseFields> {
        match self {
            TagInfo::Record(r) => r.sparse.as_ref(),
            _ => None,
        }
    }

    /// What a block of `len` elements with this tag holds for `field` of the
    /// type a term reads or writes it through. The one
    /// place that knows how the elements of a block stand to such a field.
    ///
    /// The type can be another one than the block's: a coercion (`:>`) to a
    /// type with the fields in another order moves nothing. JavaScript finds
    /// the field by its name, so a name decides, and the position only says
    /// where to look first. OCaml goes by position alone (THREE_TREES 11.4,
    /// "accepted departures", 8). A term without a name, as after a cast to a
    /// tuple, has only the position. A coercion keeps the names, optional
    /// marks and `@as` names of the fields and adds none
    /// (record_coercion.ml:15-58), so it always finds a written field.
    ///
    /// The inline record of a constructor goes by name for a term that is for
    /// this constructor, else by position, as in OCaml: a `switch` that is not
    /// decided here has arms for other constructors, whose fields can have the
    /// same names at other positions (js_pass_flatten_and_mark_dead.ml:297-317).
    /// Those arms do not run.
    ///
    /// Cost: one compare of names, and for a sparse record O(log of its
    /// elements). Only when the field at the position has another name, or is
    /// not written, that of `ArmConstructor::is` and one compare per element of
    /// the block. So the reads of one literal are quadratic in its size when it
    /// is coerced to a type with another field order, and only then. Measured
    /// for a whole compilation that reads every field, in millions of
    /// instructions, same order, reversed order and OCaml: 100 fields 106, 107,
    /// 92; 1,000 fields 307, 364, 730; 2,000 fields 614, 772, 1,596; 5,000
    /// fields 2,568, 3,839, 5,058. An index by name would cost every record type
    /// for literals nobody writes.
    pub fn field_at(&self, field: FieldRef<'_>, len: usize) -> FieldAt {
        let at = self.element_at(field.position, len);
        let Some(name) = field.name else { return at };
        let (fields, sparse) = match self {
            TagInfo::Record(record) => (&record.fields, record.sparse.is_some()),
            TagInfo::RecordInlined(record) => (&record.fields, false),
            _ => return at,
        };
        if let FieldAt::Written(element) = at
            && fields.get(element).is_some_and(|(field, _)| field == name)
        {
            return at;
        }
        if let TagInfo::RecordInlined(record) = self
            && !field.constructor.is(&record.name)
        {
            return at;
        }
        if let Some(element) = fields.iter().position(|(field, _)| field == name) {
            return FieldAt::Written(element);
        }
        // Only through a cast to another record type, unless the record is
        // sparse. The reader keeps the read, which gives `undefined`.
        if !sparse || at == FieldAt::Missing {
            return FieldAt::Missing;
        }
        FieldAt::NotWritten
    }

    /// [`TagInfo::field_at`] for the position alone.
    fn element_at(&self, position: i32, len: usize) -> FieldAt {
        let Ok(at) = u32::try_from(position) else { return FieldAt::Missing };
        match self.sparse() {
            None if (at as usize) < len => FieldAt::Written(at as usize),
            None => FieldAt::Missing,
            Some(sparse) => match sparse.positions.binary_search(&at) {
                Ok(element) => FieldAt::Written(element),
                Err(_) if (at as usize) < sparse.count() => FieldAt::NotWritten,
                Err(_) => FieldAt::Missing,
            },
        }
    }

    /// The position in the block's own type of the element `element`. O(1).
    pub fn position_of(&self, element: usize) -> i32 {
        self.sparse().map_or(element, |sparse| sparse.positions[element] as usize) as i32
    }

    /// Number of fields visible to OCaml-shape optimization decisions.
    pub fn logical_field_count(&self) -> usize {
        match self {
            TagInfo::Record(r) => r.sparse.as_ref().map_or(r.fields.len(), SparseFields::count),
            TagInfo::RecordInlined(r) => r.fields.len(),
            _ => 0,
        }
    }

    /// `(name, optional)` per field of a record or inlined record block.
    pub fn record_fields(&self) -> Option<&[(String, bool)]> {
        match self {
            TagInfo::Record(r) => Some(&r.fields),
            TagInfo::RecordInlined(r) => Some(&r.fields),
            _ => None,
        }
    }

    /// Create a module tag info
    pub fn module(fields: Vec<String>) -> Self {
        TagInfo::Module(fields)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_tag_values() {
        let cons = TagInfo::constructor("Some", 1);
        assert!(matches!(cons, TagInfo::Constructor(_)));

        let cons2 = TagInfo::constructor("Cons", 2);
        assert!(matches!(cons2, TagInfo::Constructor(_)));

        let tuple = TagInfo::tuple();
        assert!(matches!(tuple, TagInfo::Tuple));
    }

    #[test]
    fn a_field_is_found_by_its_position_in_the_type() {
        use FieldAt::{Missing, NotWritten, Written};
        let mut tag = TagInfo::record(vec![("b".into(), false), ("d".into(), false)], MutableFlag::Immutable);
        let at = |tag: &TagInfo| [-1, 0, 1, 2, 3, 4, 5].map(|position| tag.field_at(FieldRef::at(position), 2));
        assert_eq!(at(&tag), [Missing, Written(0), Written(1), Missing, Missing, Missing, Missing]);
        let TagInfo::Record(record) = &mut tag else { unreachable!() };
        record.sparse = Some(SparseFields::for_test(5, vec![1, 3]));
        assert_eq!(at(&tag), [Missing, NotWritten, Written(0), NotWritten, Written(1), NotWritten, Missing]);
        assert_eq!(tag.logical_field_count(), 5);
        assert_eq!([0, 1].map(|element| tag.position_of(element)), [1, 3]);
    }

    /// Two lists are equal by their labels, whatever number the unit that made
    /// one gave it; a list that was written and read back has none.
    #[test]
    fn label_lists_of_two_units_compare_by_their_labels() {
        let list = |name: &str, optional, number| Arc::new(LabelList { labels: vec![("a".into(), false), (name.into(), optional)], number });
        assert_eq!(list("p", true, 1), list("p", true, 2));
        assert_ne!(list("p", true, 1), list("q", true, 1));
        assert_ne!(list("p", true, 1), list("p", false, 1));
        let sparse = SparseFields { positions: vec![0], labels: list("p", true, 3) };
        let bytes = crate::binser::to_vec(&sparse).unwrap();
        let read: SparseFields = crate::binser::from_slice(&bytes).unwrap();
        assert_eq!((&read, read.count(), read.labels.number), (&sparse, 2, 0));
    }

    /// The field `b` stands at 0 and `d` at 1 of the block. A type that a value
    /// was coerced to has them elsewhere.
    #[test]
    fn a_name_decides_which_field_a_term_means() {
        use FieldAt::{Missing, NotWritten, Written};
        let fields = || vec![("b".to_string(), false), ("d".to_string(), false)];
        let at = |tag: &TagInfo, position, name| tag.field_at(FieldRef::named(position, Some(name)), 2);
        let mut tag = TagInfo::record(fields(), MutableFlag::Immutable);
        for position in [-1, 0, 1, 7] {
            assert_eq!([at(&tag, position, "b"), at(&tag, position, "d")], [Written(0), Written(1)]);
            assert_eq!(at(&tag, position, "a"), Missing);
        }
        let TagInfo::Record(record) = &mut tag else { unreachable!() };
        record.sparse = Some(SparseFields::for_test(5, vec![1, 3]));
        for position in 0..5 {
            assert_eq!([at(&tag, position, "b"), at(&tag, position, "d")], [Written(0), Written(1)]);
            assert_eq!(at(&tag, position, "a"), NotWritten);
        }
        assert_eq!(at(&tag, 5, "a"), Missing);
        // An inline record: by name for its own constructor, by position for
        // a term of another one or of none that is known.
        let TagInfo::Constructor(constructor) = TagInfo::constructor("C", 2) else { unreachable!() };
        let tag = TagInfo::RecordInlined(Box::new(RecordInlinedTag {
            name: "C".into(),
            num_nonconst: 2,
            fields: fields(),
            mutable_flag: MutableFlag::Immutable,
            runtime: Box::new(crate::types::VariantBlock::Tagged(*constructor.runtime)),
        }));
        assert_eq!([at(&tag, 0, "d"), at(&tag, 0, "a"), at(&tag, 2, "b")], [Written(0), Written(0), Missing]);
        let of = |constructor, position, name| {
            let constructor = crate::lambda::lam_compat::ArmConstructor::new(constructor);
            tag.field_at(FieldRef { position, name: Some(name), constructor }, 2)
        };
        assert_eq!([of("D", 0, "d"), of("D", 0, "a"), of("D", 2, "b")], [Written(0), Written(0), Missing]);
        assert_eq!([of("C", 0, "d"), of("C", 0, "a"), of("C", 2, "b")], [Written(1), Missing, Written(0)]);
    }

    #[test]
    fn test_mutable_flag() {
        let immutable_record =
            TagInfo::record(vec![("x".to_string(), false)], MutableFlag::Immutable);
        assert_eq!(immutable_record.mutable_flag(), MutableFlag::Immutable);

        let ref_tag = TagInfo::ref_tag();
        assert_eq!(ref_tag.mutable_flag(), MutableFlag::Mutable);

        let tuple = TagInfo::tuple();
        assert_eq!(tuple.mutable_flag(), MutableFlag::Immutable);
    }

    #[test]
    fn test_ref_tag() {
        let ref_tag = TagInfo::ref_tag();
        match ref_tag {
            TagInfo::Record(r) => {
                assert_eq!(r.fields.len(), 1);
                assert_eq!(r.fields[0].0, "contents");
                assert!(!r.fields[0].1); // not optional
                assert_eq!(r.mutable_flag, MutableFlag::Mutable);
            }
            _ => panic!("Expected Record"),
        }
    }
}
