//! Lambda compatibility types.
//!
//! This module contains types that are shared between Lambda IR and other
//! parts of the compiler, maintaining compatibility with the OCaml types.

use crate::name::Name;

/// Comparison operators
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Comparison {
    /// Equal
    Eq,
    /// Not equal
    Neq,
    /// Less than
    Lt,
    /// Greater than
    Gt,
    /// Less than or equal
    Le,
    /// Greater than or equal
    Ge,
}

impl Comparison {
    /// Compare two i32 values
    pub fn cmp_int32(self, a: i32, b: i32) -> bool {
        match self {
            Comparison::Eq => a == b,
            Comparison::Neq => a != b,
            Comparison::Lt => a < b,
            Comparison::Gt => a > b,
            Comparison::Le => a <= b,
            Comparison::Ge => a >= b,
        }
    }

    /// Compare two f64 values
    pub fn cmp_float(self, a: f64, b: f64) -> bool {
        match self {
            Comparison::Eq => a == b,
            Comparison::Neq => a != b,
            Comparison::Lt => a < b,
            Comparison::Gt => a > b,
            Comparison::Le => a <= b,
            Comparison::Ge => a >= b,
        }
    }
}

/// Let binding kind
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum LetKind {
    /// Strict evaluation (evaluated immediately)
    Strict,
    /// Alias (may be inlined)
    Alias,
    /// Strict evaluation with optional unused binding
    StrictOpt,
    /// Variable (mutable)
    Variable,
}

/// Field debug info for record/tuple field access
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum FieldDbgInfo {
    /// Record field
    Record {
        /// The field name.
        name: Name,
    },
    /// Module field
    Module {
        /// The field name.
        name: Name,
    },
    /// Inlined record field
    RecordInline {
        /// The field name.
        name: Name,
        /// The constructor whose payload the record is.
        constructor: ArmConstructor,
    },
    /// Record extension field
    RecordExtension {
        /// The field name.
        name: Name,
    },
    /// Tuple field
    Tuple,
    /// Poly variant tag
    PolyVarTag,
    /// Poly variant content
    PolyVarContent,
    /// Extension field
    Extension,
    /// Variant field
    Variant,
    /// List cons field
    Cons,
}

/// The constructor whose inline record a read or a write is for, as 20 bits of
/// a hash of its name, or 0 when it is not known. Only
/// [`TagInfo::field_at`](super::TagInfo::field_at) asks for it. Two constructors
/// with one number are harmless: an arm that runs has the constructor of its
/// value, so its number is always the right one, and in an arm that does not
/// run another field is shown.
///
/// It takes no part in a comparison: OCaml merges equal arms of two
/// constructors, and has no such number. A hash that finds equal terms must
/// leave it out too ([`Primitive::compared`](super::Primitive::compared)); this
/// type has no `Hash`. It is written to a `.cmj`, and terms that are interned
/// by their encoding keep it: each read must have its own.
#[derive(Debug, Clone, Copy, serde::Serialize, serde::Deserialize)]
pub struct ArmConstructor(u32);

impl PartialEq for ArmConstructor {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for ArmConstructor {}

impl ArmConstructor {
    /// Bits of a number.
    pub const BITS: u32 = 20;
    /// No constructor that is known.
    pub const UNKNOWN: ArmConstructor = ArmConstructor(0);

    /// FNV-1a, the same on every machine. Cost: one step per byte.
    pub fn new(name: &str) -> Self {
        let hash = name.bytes().fold(0x811c_9dc5_u32, |hash, byte| (hash ^ u32::from(byte)).wrapping_mul(0x0100_0193));
        ArmConstructor(((hash ^ (hash >> Self::BITS)) & ((1 << Self::BITS) - 1)).max(1))
    }

    /// The number `raw`, from [`ArmConstructor::raw`].
    pub fn from_raw(raw: u32) -> Self {
        ArmConstructor(raw)
    }

    /// The number, below `1 << BITS`.
    pub fn raw(self) -> u32 {
        self.0
    }

    /// Whether this can be the constructor `name`. Cost: that of `new`.
    pub fn is(self, name: &str) -> bool {
        self.0 == Self::new(name).0
    }
}

/// The field a term reads or writes, as the type of the term has it.
#[derive(Debug, Clone, Copy)]
pub struct FieldRef<'a> {
    /// Its position in the type.
    pub position: i32,
    /// Its name; `None` for a part without one, as of a tuple.
    pub name: Option<&'a str>,
    /// The constructor, when the type is an inline record.
    pub constructor: ArmConstructor,
}

impl<'a> FieldRef<'a> {
    /// The part at `position`, without a name.
    pub fn at(position: i32) -> Self {
        Self::named(position, None)
    }

    /// The field `name` at `position` of a type that is no inline record.
    pub fn named(position: i32, name: Option<&'a str>) -> Self {
        FieldRef { position, name, constructor: ArmConstructor::UNKNOWN }
    }
}

impl FieldDbgInfo {
    /// The same without the constructor: what a comparison sees. O(1).
    pub fn compared(self) -> Self {
        match self {
            FieldDbgInfo::RecordInline { name, .. } => {
                FieldDbgInfo::RecordInline { name, constructor: ArmConstructor::UNKNOWN }
            }
            _ => self,
        }
    }

    /// The field that a read at `position` with this information is of.
    pub fn field(&self, position: i32) -> FieldRef<'_> {
        FieldRef { position, name: self.name(), constructor: self.constructor() }
    }

    /// The constructor of an inline record. O(1).
    pub fn constructor(&self) -> ArmConstructor {
        match self {
            FieldDbgInfo::RecordInline { constructor, .. } => *constructor,
            _ => ArmConstructor::UNKNOWN,
        }
    }

    /// Get the field name if available
    pub fn name(&self) -> Option<&str> {
        match self {
            FieldDbgInfo::Record { name }
            | FieldDbgInfo::Module { name }
            | FieldDbgInfo::RecordInline { name, .. }
            | FieldDbgInfo::RecordExtension { name } => Some(name.as_str()),
            FieldDbgInfo::Tuple
            | FieldDbgInfo::PolyVarTag
            | FieldDbgInfo::PolyVarContent
            | FieldDbgInfo::Extension
            | FieldDbgInfo::Variant
            | FieldDbgInfo::Cons => None,
        }
    }
}

/// Set field debug info for record field mutation
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum SetFieldDbgInfo {
    /// Record set
    RecordSet(Name),
    /// Inlined record set
    RecordInlineSet(Name, ArmConstructor),
    /// Record extension set
    RecordExtensionSet(Name),
}

impl SetFieldDbgInfo {
    /// The same without the constructor: what a comparison sees. O(1).
    pub fn compared(self) -> Self {
        match self {
            SetFieldDbgInfo::RecordInlineSet(name, _) => {
                SetFieldDbgInfo::RecordInlineSet(name, ArmConstructor::UNKNOWN)
            }
            _ => self,
        }
    }

    /// The field that a write at `position` with this information is of.
    pub fn field(&self, position: i32) -> FieldRef<'_> {
        FieldRef { position, name: Some(self.name()), constructor: self.constructor() }
    }

    /// The constructor of an inline record. O(1).
    pub fn constructor(&self) -> ArmConstructor {
        match self {
            SetFieldDbgInfo::RecordInlineSet(_, constructor) => *constructor,
            _ => ArmConstructor::UNKNOWN,
        }
    }

    /// Get the field name
    pub fn name(&self) -> &str {
        match self {
            SetFieldDbgInfo::RecordSet(name)
            | SetFieldDbgInfo::RecordInlineSet(name, _)
            | SetFieldDbgInfo::RecordExtensionSet(name) => name.as_str(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_comparison_int32() {
        assert!(Comparison::Eq.cmp_int32(5, 5));
        assert!(!Comparison::Eq.cmp_int32(5, 6));

        assert!(Comparison::Neq.cmp_int32(5, 6));
        assert!(!Comparison::Neq.cmp_int32(5, 5));

        assert!(Comparison::Lt.cmp_int32(5, 6));
        assert!(!Comparison::Lt.cmp_int32(6, 5));

        assert!(Comparison::Gt.cmp_int32(6, 5));
        assert!(!Comparison::Gt.cmp_int32(5, 6));

        assert!(Comparison::Le.cmp_int32(5, 5));
        assert!(Comparison::Le.cmp_int32(5, 6));
        assert!(!Comparison::Le.cmp_int32(6, 5));

        assert!(Comparison::Ge.cmp_int32(5, 5));
        assert!(Comparison::Ge.cmp_int32(6, 5));
        assert!(!Comparison::Ge.cmp_int32(5, 6));
    }

    #[test]
    fn test_comparison_float() {
        assert!(Comparison::Eq.cmp_float(5.0, 5.0));
        assert!(!Comparison::Eq.cmp_float(5.0, 5.1));

        assert!(Comparison::Lt.cmp_float(5.0, 5.1));
        assert!(Comparison::Gt.cmp_float(5.1, 5.0));
    }

    #[test]
    fn test_field_dbg_info_name() {
        let record = FieldDbgInfo::Record {
            name: Name::new("field"),
        };
        assert_eq!(record.name(), Some("field"));

        let tuple = FieldDbgInfo::Tuple;
        assert_eq!(tuple.name(), None);
    }

    #[test]
    fn test_set_field_dbg_info_name() {
        let set = SetFieldDbgInfo::RecordSet(Name::new("contents"));
        assert_eq!(set.name(), "contents");
    }
}
