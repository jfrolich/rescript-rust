//! The literals of the builder whose form depends on their shape
//! (THREE_TREES 11.4, "T6c: the shaped literals"): array, object, block,
//! `Some`, spread, `await`, template and tagged template, JSON, the flat
//! call, the record rest, and the field a thrown exception gets.
//!
//! A block is a value of the source (a record, a constructor, a module, an
//! exception, a tuple); its form is decided once, by [`Form::of`], from the
//! tag information the caller lends, and written by one loop over the
//! operands since the mark. What the print form adds to the operands or
//! leaves out of them is in the block's [`Shape`]: the operands are read
//! back by their index without the tag information.
//!
//! # The flags of a node
//!
//! As the table of `emit/builder.rs`, from `bir/j/facts.rs`.
//!
//! | Kind | `PURE` and `STRICT` | `DELAY_SAFE` | `SUBEXPR` | `DUPLICABLE` |
//! | --- | --- | --- | --- | --- |
//! | `Array` | all | all | all | no |
//! | `BlockLit` | all | all | no | no |
//! | `Object` | no general spread, and all | no spread, and all | no | no |
//! | `Optional` | operand | operand | no | no |
//! | `Template` | all | all | no interpolation | no interpolation |
//! | `Tagged` | all, the tag too | no | no | no |
//! | `Json` | yes | yes | yes | no |
//! | `Spread`, `Await`, `FlatCall`, `RecordRest` | no | no | no | no |
//!
//! # Nodes without a row
//!
//! The parts of a print form that are no operand have no row (`node_id` 0):
//! a key, the literal of a tag, `Error: new Error()`, the arrow a record
//! rest calls, `Primitive_option.some`, the member read `.apply`. Only the
//! last holds an operand, and [`callee`] looks through it.
//!
//! A spread and a `Some` that prints as its value have a row and no syntax
//! of their own. Their node is a parenthesized expression around the value,
//! which `oxc_codegen` prints as the value, in flight and in the tree: every
//! operand is an `&Expression` whose `node_id` gives its row.
//!
//! A constructor that returns `Err` gives the unit up: what it took of its
//! operands is dropped, the rest may stay on the stack, and only
//! [`Builder::clear`] may follow.
use super::builder::{Builder, INHERITED, J, Kind, MISPLACED_SPREAD, Mark, PURITY, Row, flag, of_operand};
use super::literal;
use crate::lambda::{SwitchCaseTag, TagInfo};
use crate::types::{VariantBlock, VariantLiteralTag};
use oxc_allocator::{Box as ArenaBox, GetAllocator, Vec as ArenaVec};
use crate::lambda::LamLoc;
use oxc_ast::{ast::*, builder::AstBuilder};
use oxc_span::SPAN;
use oxc_syntax::node::NodeId;

/// What the print form of one block literal adds and leaves out. 16 bytes,
/// one per block literal in `Builder::shapes`, never changed: two nodes may
/// share it. The number of operands is that of the elements or properties
/// written, less `leading` and `trailing`, plus `omitted`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Shape {
    /// The lowering's id of the tag information.
    pub info: u32,
    /// The run of `Builder::omitted` that lists the operands not written, in
    /// ascending order.
    omitted_at: u32,
    omitted: u32,
    /// Properties before the operands: the tag of a variant.
    leading: u8,
    /// Properties after the operands: the debug name of a variant, the
    /// `Error` of a thrown exception.
    trailing: u8,
    /// The block is an exception ([`Builder::with_stack`]).
    exception: bool,
}

impl Shape {
    /// Where the operands are among the `count` properties written. O(1).
    pub(super) fn written(&self, count: usize) -> std::ops::Range<usize> {
        usize::from(self.leading)..count - usize::from(self.trailing)
    }

    /// The run of `Builder::omitted`. O(1).
    pub(super) fn run(&self) -> std::ops::Range<usize> {
        self.omitted_at as usize..(self.omitted_at + self.omitted) as usize
    }
}

/// An operand of a block that is not written: an optional field whose value
/// is `undefined`. The operand's index, and in the low bit whether the
/// `undefined` stands for the unit value. 4 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Omitted(u32);

impl Omitted {
    /// The operand's index. O(1).
    pub(super) fn index(self) -> usize {
        self.0 as usize >> 1
    }

    /// Whether it is the unit value. O(1).
    pub(super) fn is_unit(self) -> bool {
        self.0 & 1 == 1
    }
}

/// A literal a constructor or a clause of a `switch` is told by, borrowed
/// from the tag information. 24 bytes: a slice and a tag.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Scalar<'t> {
    String(&'t str),
    Int(i64),
    /// The float as it is spelled.
    Float(&'t str),
    /// The bigint as it is spelled, with its sign.
    BigInt(&'t str),
    Bool(bool),
    Null,
    Undefined,
}

impl<'t> From<&'t VariantLiteralTag> for Scalar<'t> {
    /// An integer is an `int` of 32 bits, as OCaml's `small_int` and the
    /// legacy printer wrap it. O(1).
    fn from(tag: &'t VariantLiteralTag) -> Self {
        match tag {
            VariantLiteralTag::String(text) => Scalar::String(text),
            VariantLiteralTag::Int(value) => Scalar::Int(i64::from(*value as i32)),
            VariantLiteralTag::Float(text) => Scalar::Float(text),
            VariantLiteralTag::BigInt(text) => Scalar::BigInt(text),
            VariantLiteralTag::Bool(value) => Scalar::Bool(*value),
            VariantLiteralTag::Null => Scalar::Null,
            VariantLiteralTag::Undefined => Scalar::Undefined,
        }
    }
}

impl<'t> From<&'t SwitchCaseTag> for Scalar<'t> {
    /// An integer has all its digits. O(1).
    fn from(tag: &'t SwitchCaseTag) -> Self {
        match tag {
            SwitchCaseTag::String(text) => Scalar::String(text),
            SwitchCaseTag::Int(value) => Scalar::Int(*value),
            SwitchCaseTag::Float(text) => Scalar::Float(text),
            SwitchCaseTag::BigInt(text) => Scalar::BigInt(text),
            SwitchCaseTag::Bool(value) => Scalar::Bool(*value),
            SwitchCaseTag::Null => Scalar::Null,
            SwitchCaseTag::Undefined => Scalar::Undefined,
        }
    }
}

/// Whether the node has a row: it was built by a constructor of the builder
/// and is no part of a print form. O(1).
pub(super) fn is_row(expr: &Expression<'_>) -> bool {
    expr.node_id() != NodeId::DUMMY
}

/// One entry of an object literal: a key, or what is spread. 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Key {
    /// A property by the id of its name (a `StrId` of the caller's pool).
    Name(u32),
    /// `[Symbol.for("name")]`.
    Symbol,
    /// `...value`, which may run a getter.
    Spread,
    /// `...value` of a record: plain data.
    RecordSpread,
}

/// An operand read where it is ([`Builder::operand`]). 16 bytes.
#[derive(Clone, Copy)]
pub(crate) enum Operand<'r, 'a> {
    /// The operand's node.
    Node(&'r Expression<'a>),
    /// `undefined`, which the print form leaves out; `unit` as
    /// [`Builder::undefined`] takes it.
    Undefined { unit: bool },
    /// What an assignment writes: a name or a member read, by the row of its
    /// node.
    Written(&'r AssignmentTarget<'a>),
    /// The block literal of this number ([`Builder::declared_block`]).
    Block(u32),
    /// An element of one, by its node, with its position ([`Builder::item`]).
    Item { id: u32, loc: Option<LamLoc> },
}

/// The property a block writes each operand under. 24 bytes, one per
/// constructor call.
enum Names<'t> {
    /// A record's fields, each with whether it is optional.
    Fields(&'t [(String, bool)]),
    /// A module's fields, spelled as JavaScript identifiers.
    Module(&'t [String]),
    /// `hd`, `tl`, `_2`, ...
    List,
    /// `_0`, `_1`, ...
    Payload,
    /// `NAME`, `VAL`.
    PolyVar,
    /// `RE_EXN_ID`, then the fields named, then `_i`.
    Exception(&'t [String]),
}

/// The form of a block literal of a given number of operands.
enum Form<'t> {
    Array,
    Object {
        names: Names<'t>,
        /// The property that tells the constructor: its name and its value.
        tag: Option<(&'t str, &'t VariantLiteralTag)>,
        /// The constructor's name, for the debug property.
        constructor: Option<&'t str>,
    },
}

impl<'t> Form<'t> {
    /// OCaml `js_dump.ml:863-951`, the `Caml_block` cases of
    /// `expression_desc`. A record, inline record or module whose names are
    /// not as many as its operands is an array, as the legacy printer writes
    /// it (`print_caml_block`); OCaml raises there, as it does for a
    /// polymorphic variant that has not two operands and for a module's
    /// export block. O(1).
    fn of(tag: &'t TagInfo, count: usize) -> Self {
        let object = |names| Form::Object {
            names,
            tag: None,
            constructor: None,
        };
        match tag {
            TagInfo::Record(record) if !record.array && record.fields.len() == count => {
                object(Names::Fields(&record.fields))
            }
            TagInfo::RecordInlined(record) if record.fields.len() == count => Form::Object {
                names: Names::Fields(&record.fields),
                tag: match &*record.runtime {
                    VariantBlock::Tagged(block) => Some((
                        block.tag_name.as_deref().unwrap_or("TAG"),
                        &block.tag.literal,
                    )),
                    VariantBlock::Untagged { .. } => None,
                },
                constructor: None,
            },
            TagInfo::Module(names) if names.len() == count => object(Names::Module(names)),
            TagInfo::Constructor(constructor) if constructor.name == "::" => object(Names::List),
            TagInfo::Constructor(constructor) => Form::Object {
                names: Names::Payload,
                tag: Some((
                    constructor.runtime.tag_name.as_deref().unwrap_or("TAG"),
                    &constructor.runtime.tag.literal,
                )),
                constructor: Some(&constructor.name),
            },
            TagInfo::PolyVar(_) => {
                assert!(matches!(count, 1 | 2), "a polymorphic variant has a name and at most one value");
                object(Names::PolyVar)
            }
            TagInfo::Extension => object(Names::Exception(&[])),
            TagInfo::RecordExt { fields, .. } => object(Names::Exception(fields)),
            TagInfo::Record(_)
            | TagInfo::RecordInlined(_)
            | TagInfo::Module(_)
            | TagInfo::Tuple
            | TagInfo::Some
            | TagInfo::SomeNotNested
            | TagInfo::ModuleExport(_) => Form::Array,
        }
    }
}

impl Names<'_> {
    /// The name of operand `index`, and whether it is left out when it is
    /// `undefined`. A name that is made is written into `text`. O(length of
    /// the name).
    fn get<'s>(&'s self, index: usize, text: &'s mut String) -> (&'s str, bool) {
        use std::fmt::Write;
        let name = match self {
            Names::Fields(fields) => return (&fields[index].0, fields[index].1),
            Names::Module(names) => return (literal::module_field(&names[index], text), false),
            Names::List => ["hd", "tl"].get(index).copied(),
            Names::Payload => None,
            Names::PolyVar => ["NAME", "VAL"].get(index).copied(),
            Names::Exception(fields) => match index.checked_sub(1) {
                None => Some("RE_EXN_ID"),
                Some(field) => fields.get(field).map(String::as_str),
            },
        };
        let name = name.unwrap_or_else(|| {
            text.clear();
            write!(text, "_{index}").expect("writing a String cannot fail");
            text
        });
        (name, false)
    }
}

/// The flags of a list of operands: what all have, and the [`INHERITED`]
/// ones any has.
struct Facts {
    all: u16,
    any: u16,
}

impl Facts {
    const NONE: Facts = Facts {
        all: u16::MAX,
        any: 0,
    };
    /// O(1).
    fn add(&mut self, row: Row) {
        self.all &= row.flags;
        self.any |= row.flags;
    }
    /// The flags of the node: those of `kept` all operands have. O(1).
    fn of(&self, kept: u16) -> u16 {
        (self.all & kept) | (self.any & INHERITED)
    }
}

/// A key of an object literal or of a pattern: an identifier, else a string;
/// `__proto__` is computed, because the plain key would set the prototype
/// (OCaml `js_dump_property.ml`, `property_key`). The name is compared as it
/// is spelled, before the quotes of an exotic one go. O(length): copied into
/// the arena.
pub(super) fn property_key<'a>(name: &str, ast: &AstBuilder<'a>) -> (PropertyKey<'a>, bool) {
    let computed = name == "__proto__";
    let (name, identifier) = literal::member_form(name);
    if identifier && !computed {
        let name = IdentifierName::new(SPAN, ast.allocator().alloc_str(name), ast);
        return (
            PropertyKey::StaticIdentifier(ArenaBox::new_in(name, ast)),
            false,
        );
    }
    (PropertyKey::from(string(name, ast)), computed)
}

/// A string literal without a row. O(length).
fn string<'a>(text: &str, ast: &AstBuilder<'a>) -> Expression<'a> {
    let text = literal::arena_string(text, ast.allocator());
    Expression::new_string_literal(SPAN, text, None, ast)
}

/// An identifier without a row. O(1).
fn identifier<'a>(name: &'static str, ast: &AstBuilder<'a>) -> Expression<'a> {
    Expression::new_identifier(SPAN, name, ast)
}

/// `object.name`, without a row. O(1).
fn member<'a>(object: Expression<'a>, name: &'static str, ast: &AstBuilder<'a>) -> Expression<'a> {
    let name = IdentifierName::new(SPAN, name, ast);
    Expression::new_static_member_expression(SPAN, object, name, false, ast)
}

/// `key: value`. O(1).
pub(super) fn property<'a>(
    (key, computed): (PropertyKey<'a>, bool),
    value: Expression<'a>,
    ast: &AstBuilder<'a>,
) -> ObjectPropertyKind<'a> {
    let property = ObjectProperty::new(
        SPAN,
        PropertyKind::Init,
        key,
        value,
        false,
        false,
        computed,
        ast,
    );
    ObjectPropertyKind::ObjectProperty(ArenaBox::new_in(property, ast))
}

/// The `node_id` of the property of an optional field that is written: a
/// property has no row, and this is no row's index. It is what
/// `Builder::substitute_parameters` knows such a field by; whoever makes the property
/// again writes it again.
const OPTIONAL: NodeId = NodeId::from_usize(u32::MAX as usize - 1);

/// Whether a property of a block is a field that is left out when its value
/// is `undefined`. O(1).
pub(super) fn is_optional(entry: &ObjectPropertyKind<'_>) -> bool {
    matches!(entry, ObjectPropertyKind::ObjectProperty(node) if node.node_id.get() == OPTIONAL)
}

/// The key `[Symbol.for("name")]`. O(1).
pub(super) fn symbol_key<'a>(ast: &AstBuilder<'a>) -> (PropertyKey<'a>, bool) {
    let mut arguments = ArenaVec::with_capacity_in(1, ast);
    arguments.push(Argument::from(string("name", ast)));
    let callee = member(identifier("Symbol", ast), "for", ast);
    let key = Expression::new_call_expression(SPAN, callee, None, arguments, false, ast);
    (PropertyKey::from(key), true)
}

/// `...value`, without a row. O(1).
pub(super) fn spread<'a>(value: Expression<'a>, ast: &AstBuilder<'a>) -> ArenaBox<'a, SpreadElement<'a>> {
    ArenaBox::new_in(SpreadElement::new(SPAN, value, ast), ast)
}

/// An operand as an argument: a spread is written `...value` around its own
/// node. O(1).
pub(super) fn argument<'a>(operand: J<'a>, ast: &AstBuilder<'a>) -> Argument<'a> {
    if operand.row.kind == Kind::Spread {
        Argument::SpreadElement(spread(operand.expr, ast))
    } else {
        Argument::from(operand.expr)
    }
}

/// The operand an argument holds: the spread itself for `...value`. O(1).
pub(super) fn argument_value<'s, 'a>(argument: &'s Argument<'a>) -> &'s Expression<'a> {
    match argument {
        Argument::SpreadElement(node) => &node.argument,
        argument => argument.to_expression(),
    }
}

/// [`argument_value`], to be changed. O(1).
pub(super) fn argument_value_mut<'s, 'a>(argument: &'s mut Argument<'a>) -> &'s mut Expression<'a> {
    match argument {
        Argument::SpreadElement(node) => &mut node.argument,
        argument => argument.to_expression_mut(),
    }
}

/// The operand an element of an array holds, as [`argument_value`]. O(1).
pub(super) fn element_value<'s, 'a>(element: &'s ArrayExpressionElement<'a>) -> &'s Expression<'a> {
    match element {
        ArrayExpressionElement::SpreadElement(node) => &node.argument,
        element => element.to_expression(),
    }
}

/// [`element_value`], to be changed. O(1).
pub(super) fn element_value_mut<'s, 'a>(
    element: &'s mut ArrayExpressionElement<'a>,
) -> &'s mut Expression<'a> {
    match element {
        ArrayExpressionElement::SpreadElement(node) => &mut node.argument,
        element => element.to_expression_mut(),
    }
}

/// The value of an entry of an object: of a spread, what is spread. O(1).
pub(super) fn property_value<'s, 'a>(entry: &'s ObjectPropertyKind<'a>) -> &'s Expression<'a> {
    match entry {
        ObjectPropertyKind::ObjectProperty(node) => &node.value,
        ObjectPropertyKind::SpreadProperty(node) => &node.argument,
    }
}

/// [`property_value`], to be changed. O(1).
pub(super) fn property_value_mut<'s, 'a>(
    entry: &'s mut ObjectPropertyKind<'a>,
) -> &'s mut Expression<'a> {
    match entry {
        ObjectPropertyKind::ObjectProperty(node) => &mut node.value,
        ObjectPropertyKind::SpreadProperty(node) => &mut node.argument,
    }
}

/// The operand in the callee of a call: the callee; of a flat call, what
/// `.apply` is read from; `None` for a callee the print form makes,
/// `Primitive_option.some` and the arrow of a record rest. Any other callee
/// without a row is given, for the assertion of `Builder::attach` to refuse.
/// O(1).
pub(super) fn callee<'s, 'a>(callee: &'s Expression<'a>) -> Option<&'s Expression<'a>> {
    if callee.node_id() != NodeId::DUMMY {
        return Some(callee);
    }
    match callee {
        Expression::ArrowFunctionExpression(_) => None,
        Expression::StaticMemberExpression(member) => match &member.object {
            Expression::Identifier(name) if name.node_id.get() == NodeId::DUMMY => None,
            object => Some(object),
        },
        callee => Some(callee),
    }
}

/// Takes the span of every node away.
pub(super) struct NoSpans;
impl oxc_ast_visit::VisitMut<'_> for NoSpans {
    fn visit_span(&mut self, span: &mut oxc_span::Span) {
        *span = SPAN;
    }
}

impl<'a> Builder<'a> {
    /// Room for `blocks` block literals that leave out `omitted` operands:
    /// at most two allocations, none when the capacity is there.
    #[cfg(test)]
    pub fn reserve_shapes(&mut self, blocks: usize, omitted: usize) {
        self.shapes.reserve(blocks);
        self.omitted.reserve(omitted);
    }

    /// A node around `value` that prints as `value` (the header). O(1).
    fn around(&mut self, value: J<'a>, row: Row) -> J<'a> {
        let expr = Expression::new_parenthesized_expression(SPAN, value.expr, &self.ast);
        self.attach(expr, row)
    }

    /// `...value`, to be pushed as an operand of an array, a block that is an
    /// array, a call or a `new`; it stands nowhere else: a constructor that
    /// returns a `Result` refuses it, any other asserts it in a debug build.
    /// O(1).
    pub fn spread(&mut self, value: J<'a>) -> J<'a> {
        let flags = of_operand(value.row, 0);
        self.around(
            value,
            Row {
                flags,
                kind: Kind::Spread,
                aux: 0,
                payload: 0,
            },
        )
    }

    /// `Some(value)`: the value itself without `module`, else
    /// `module.some(value)`, without an argument for the unit value (OCaml
    /// `js_dump.ml:859`, whose call drops it as every call does). `module` is
    /// the variable of the import of `Primitive_option`. It is a variable and
    /// no text because the import can be named otherwise, in a unit that has a
    /// module of that name; the name is read when the unit is printed. O(1).
    pub fn optional(&mut self, value: J<'a>, module: Option<u32>) -> J<'a> {
        let flags = of_operand(value.row, PURITY | flag::DELAY_SAFE);
        let row = Row {
            flags,
            kind: Kind::Optional,
            aux: u8::from(module.is_none()),
            payload: 0,
        };
        let Some(module) = module else { return self.around(value, row) };
        let unit = value.row.kind == Kind::Undefined && value.row.aux == 1;
        let mut arguments = ArenaVec::with_capacity_in(usize::from(!unit), &self.ast);
        if !unit {
            arguments.push(Argument::from(value.expr));
        }
        let module = Expression::Identifier(ArenaBox::new_in(self.occurrence(module), &self.ast));
        let some = member(module, "some", &self.ast);
        let expr = Expression::new_call_expression(SPAN, some, None, arguments, false, &self.ast);
        self.attach(expr, row)
    }

    /// `await value`. O(1).
    pub fn await_(&mut self, value: J<'a>) -> J<'a> {
        let flags = of_operand(value.row, 0);
        let expr = Expression::new_await_expression(SPAN, value.expr, &self.ast);
        self.attach(
            expr,
            Row {
                flags,
                kind: Kind::Await,
                aux: 0,
                payload: 0,
            },
        )
    }

    /// The operands since `mark` as the elements of an array. One step per
    /// operand.
    fn elements(&mut self, mark: Mark) -> (ArenaVec<'a, ArrayExpressionElement<'a>>, Facts) {
        let start = mark.0 as usize;
        let count = self.operands.len() - start;
        let mut elements = ArenaVec::with_capacity_in(count, &self.ast);
        let mut facts = Facts::NONE;
        for operand in self.operands.drain(start..) {
            facts.add(operand.row);
            elements.push(if operand.row.kind == Kind::Spread {
                ArrayExpressionElement::SpreadElement(spread(operand.expr, &self.ast))
            } else {
                ArrayExpressionElement::from(operand.expr)
            });
        }
        self.steps += count as u64;
        (elements, facts)
    }

    /// `[operands since mark]`; `mutability` is the `aux` of [`Kind::Array`].
    /// One step per operand.
    pub fn array(&mut self, mark: Mark, mutability: u8) -> J<'a> {
        let (elements, facts) = self.elements(mark);
        let flags = facts.of(PURITY | flag::DELAY_SAFE | flag::SUBEXPR);
        let expr = Expression::new_array_expression(SPAN, elements, &self.ast);
        self.attach(
            expr,
            Row {
                flags,
                kind: Kind::Array,
                aux: mutability,
                payload: 0,
            },
        )
    }

    /// An object literal of the operands since `mark`, each under its key of
    /// `keys`; `text` gives the text of a name, `info` is the lowering's id of
    /// the keys. Two keys of one name are both written. A spread is an entry
    /// of `keys` and not an operand of [`Builder::spread`]: such an operand is
    /// `Err`. One step per operand, and the bytes of its key. Panics when the
    /// operands are not as many as the keys.
    pub fn object<'s>(
        &mut self,
        mark: Mark,
        keys: impl ExactSizeIterator<Item = Key>,
        text: impl Fn(u32) -> &'s str,
        info: u32,
    ) -> J<'a> {
        let start = mark.0 as usize;
        let count = self.operands.len() - start;
        assert_eq!(count, keys.len(), "one operand per key of the object");
        let mut properties = ArenaVec::with_capacity_in(count, &self.ast);
        let mut facts = Facts::NONE;
        let (mut kept, mut runs) = (PURITY | flag::DELAY_SAFE, false);
        for (operand, key) in self.operands.drain(start..).zip(keys) {
            facts.add(operand.row);
            assert!(operand.row.kind != Kind::Spread, "{MISPLACED_SPREAD}");
            let key = match key {
                Key::Name(name) => property_key(text(name), &self.ast),
                Key::Symbol => symbol_key(&self.ast),
                Key::Spread | Key::RecordSpread => {
                    runs |= key == Key::Spread;
                    kept &= if key == Key::Spread { 0 } else { PURITY };
                    let entry = spread(operand.expr, &self.ast);
                    properties.push(ObjectPropertyKind::SpreadProperty(entry));
                    continue;
                }
            };
            properties.push(property(key, operand.expr, &self.ast));
        }
        self.steps += count as u64;
        let expr = Expression::new_object_expression(SPAN, properties, &self.ast);
        let flags = facts.of(kept);
        self.attach(
            expr,
            Row {
                flags,
                kind: Kind::Object,
                aux: u8::from(runs),
                payload: info,
            },
        )
    }

    /// The literal `tag` (OCaml `js_exp_make.ml`, `literal_tag`), without a
    /// row: a leaf of the print form. O(length of the literal).
    pub(super) fn scalar(&mut self, tag: Scalar<'_>) -> Expression<'a> {
        match tag {
            Scalar::String(text) => string(text, &self.ast),
            Scalar::Int(value) => {
                let literal = self.numeric(value.unsigned_abs() as f64);
                if value < 0 {
                    self.negation(literal)
                } else {
                    literal
                }
            }
            Scalar::Float(text) => self.float_literal(text),
            Scalar::BigInt(text) => {
                let mut digits = std::mem::take(&mut self.text);
                let positive = crate::types::typecore::parse_bigint_literal_into(text, &mut digits);
                let literal = self.bigint_literal(positive, &digits);
                self.text = digits;
                literal
            }
            Scalar::Bool(value) => Expression::new_boolean_literal(SPAN, value, &self.ast),
            Scalar::Null => Expression::new_null_literal(SPAN, &self.ast),
            Scalar::Undefined => identifier("undefined", &self.ast),
        }
    }

    /// A block literal of the operands since `mark`, in the form `tag` gives
    /// it ([`Form::of`]); `info` is the lowering's id of `tag`, `mutability`
    /// the `aux` of [`Kind::BlockLit`]. An optional field whose value is
    /// `undefined` is not written and is remembered in the block's [`Shape`].
    /// With [`Builder::debug`] a constructor's name is written last. `Err`
    /// for a polymorphic variant that has not one or two operands, a tag that
    /// is a float this compiler cannot read, and a spread in a block that is
    /// no array.
    ///
    /// One step per operand, and the bytes of its name. The properties are
    /// one arena vector with room for the operands and what the form adds
    /// (and for the `Error` of an exception that is thrown); the shape is 16
    /// bytes, and 4 per operand left out.
    pub fn block_literal(
        &mut self,
        mark: Mark,
        tag: &TagInfo,
        info: u32,
        mutability: u8,
    ) -> J<'a> {
        let start = mark.0 as usize;
        let count = self.operands.len() - start;
        let omitted_at = self.omitted.len() as u32;
        let mut shape = Shape {
            info,
            omitted_at,
            omitted: 0,
            leading: 0,
            trailing: 0,
            exception: false,
        };
        let (expr, facts) = match Form::of(tag, count) {
            Form::Array => {
                let (elements, facts) = self.elements(mark);
                (
                    Expression::new_array_expression(SPAN, elements, &self.ast),
                    facts,
                )
            }
            Form::Object {
                names,
                tag,
                constructor,
            } => {
                shape.exception = matches!(names, Names::Exception(_));
                let constructor = constructor.filter(|_| self.debug);
                shape.leading = u8::from(tag.is_some());
                shape.trailing = u8::from(constructor.is_some());
                let room =
                    count + usize::from(shape.leading + shape.trailing + u8::from(shape.exception));
                let mut properties = ArenaVec::with_capacity_in(room, &self.ast);
                if let Some((name, value)) = tag {
                    let value = self.scalar(value.into());
                    properties.push(property(property_key(name, &self.ast), value, &self.ast));
                }
                let mut facts = Facts::NONE;
                let Self {
                    ast,
                    operands,
                    omitted,
                    text,
                    ..
                } = self;
                for (index, operand) in operands.drain(start..).enumerate() {
                    facts.add(operand.row);
                    let (name, optional) = names.get(index, text);
                    match operand.row.kind {
                        Kind::Undefined if optional => {
                            omitted.push(Omitted((index as u32) << 1 | u32::from(operand.row.aux)));
                        }
                        Kind::Spread => panic!("{MISPLACED_SPREAD}"),
                        _ => {
                            let entry = property(property_key(name, ast), operand.expr, ast);
                            if let ObjectPropertyKind::ObjectProperty(node) = &entry
                                && optional
                            {
                                node.node_id.set(OPTIONAL);
                            }
                            properties.push(entry);
                        }
                    }
                }
                shape.omitted = omitted.len() as u32 - omitted_at;
                if let Some(name) = constructor {
                    properties.push(property(symbol_key(ast), string(name, ast), ast));
                }
                self.steps += count as u64;
                (
                    Expression::new_object_expression(SPAN, properties, &self.ast),
                    facts,
                )
            }
        };
        let flags = facts.of(PURITY | flag::DELAY_SAFE);
        let payload = self.shapes.len() as u32;
        self.shapes.push(shape);
        self.attach(
            expr,
            Row {
                flags,
                kind: Kind::BlockLit,
                aux: mutability,
                payload,
            },
        )
    }

    /// Take the optional fields that have become `undefined` out of a block
    /// literal that is in the tree (`Builder::substitute_parameters` put them there):
    /// the block gets the form and the row [`Builder::block_literal`] would
    /// have given it, with a shape and a run of its own. One step per operand
    /// left out, those that were included, and one read per property.
    pub(super) fn leave_out(&mut self, node: &mut ObjectExpression<'a>) {
        let id = node.node_id.get().index();
        let shape = self.shape(self.rows[id]);
        let before = shape.omitted_at as usize..(shape.omitted_at + shape.omitted) as usize;
        let omitted_at = self.omitted.len();
        let Self { rows, omitted, .. } = self;
        // The operand the next property holds, once the fields left out
        // before it are copied.
        let (mut index, mut next) = (0, before.start);
        let mut skip = usize::from(shape.leading);
        node.properties.retain(|entry| {
            if skip > 0 {
                skip -= 1;
                return true;
            }
            while next < before.end && omitted[next].0 >> 1 == index {
                omitted.push(omitted[next]);
                next += 1;
                index += 1;
            }
            let value = rows[property_value(entry).node_id().index()];
            let out = is_optional(entry) && value.kind == Kind::Undefined;
            if out {
                omitted.push(Omitted(index << 1 | u32::from(value.aux)));
            }
            index += 1;
            !out
        });
        omitted.extend_from_within(next..before.end);
        let run = (omitted.len() - omitted_at) as u32;
        self.steps += u64::from(run);
        self.rows[id].payload = self.shapes.len() as u32;
        self.shapes.push(Shape {
            omitted_at: omitted_at as u32,
            omitted: run,
            ..shape
        });
    }

    /// The value a `throw` throws: an exception block gets the field `Error:
    /// new Error()` after its own (OCaml `js_dump.ml:1540`,
    /// `exn_block_as_obj ~stack:true`), any other value is as given, a `Some`
    /// of an exception too. A block that has the field does not get it twice.
    /// O(1): the property goes into the room [`Builder::block_literal`] left,
    /// and the node gets a shape of its own.
    pub(super) fn with_stack(&mut self, mut value: J<'a>) -> J<'a> {
        if value.row.kind != Kind::BlockLit {
            return value;
        }
        let shape = self.shapes[value.row.payload as usize];
        if !shape.exception || shape.trailing != 0 {
            return value;
        }
        let Expression::ObjectExpression(object) = &mut value.expr else {
            unreachable!("an exception is built as an object")
        };
        let error = Expression::new_new_expression(
            SPAN,
            identifier("Error", &self.ast),
            None,
            ArenaVec::new_in(&self.ast),
            &self.ast,
        );
        object
            .properties
            .push(property(property_key("Error", &self.ast), error, &self.ast));
        value.row.payload = self.shapes.len() as u32;
        self.shapes.push(Shape {
            trailing: 1,
            ..shape
        });
        self.rows[value.expr.node_id().index()] = value.row;
        value
    }

    /// The value of a `throw` that is dropped: an exception loses the field
    /// [`Builder::with_stack`] gave it. O(1), as that function.
    pub(super) fn without_stack(&mut self, mut value: J<'a>) -> J<'a> {
        let Some(row) = self.unstacked(value.row) else { return value };
        let Expression::ObjectExpression(object) = &mut value.expr else {
            unreachable!("an exception is built as an object")
        };
        object.properties.pop();
        value.row = row;
        self.rows[value.expr.node_id().index()] = row;
        value
    }

    /// The row `row` of a block without the field [`Builder::with_stack`]
    /// gave it; `None` when it has none. O(1).
    pub(super) fn unstacked(&mut self, row: Row) -> Option<Row> {
        if row.kind != Kind::BlockLit {
            return None;
        }
        let shape = self.shapes[row.payload as usize];
        if !shape.exception || shape.trailing == 0 {
            return None;
        }
        self.shapes.push(Shape { trailing: 0, ..shape });
        Some(Row { payload: self.shapes.len() as u32 - 1, ..row })
    }


    /// The shape of a block literal by its row. O(1).
    pub fn shape(&self, row: Row) -> Shape {
        debug_assert_eq!(row.kind, Kind::BlockLit);
        self.shapes[row.payload as usize]
    }

    /// The template literal of `segments`, as they are spelled in the source,
    /// around `values`. The segments are not read for their value, which
    /// `oxc_codegen` does not ask for. O(bytes of the segments).
    fn quasi<'s>(
        &mut self,
        segments: impl ExactSizeIterator<Item = &'s str>,
        values: ArenaVec<'a, Expression<'a>>,
    ) -> TemplateLiteral<'a> {
        let mut quasis = ArenaVec::with_capacity_in(segments.len(), &self.ast);
        for (index, segment) in segments.enumerate() {
            self.keep_verbatim(segment);
            let raw = literal::arena_string(segment, self.ast.allocator()).into();
            let value = TemplateElementValue { raw, cooked: None };
            quasis.push(TemplateElement::new(
                SPAN,
                value,
                index == values.len(),
                &self.ast,
            ));
        }
        TemplateLiteral::new(SPAN, quasis, values, &self.ast)
    }

    /// The operands since `mark` as the values of a template of `segments`
    /// segments: `Err` when these are not one more, and for a spread. One
    /// step per operand.
    fn values(
        &mut self,
        mark: Mark,
        segments: usize,
    ) -> (ArenaVec<'a, Expression<'a>>, Facts) {
        let start = mark.0 as usize;
        let count = self.operands.len() - start;
        assert_eq!(segments, count + 1, "the segments of a template stand around its values");
        let mut values = ArenaVec::with_capacity_in(count, &self.ast);
        let mut facts = Facts::NONE;
        for operand in self.operands.drain(start..) {
            assert!(operand.row.kind != Kind::Spread, "{MISPLACED_SPREAD}");
            facts.add(operand.row);
            values.push(operand.expr);
        }
        self.steps += count as u64;
        (values, facts)
    }

    /// The template of `segments` and the operands since `mark` between them,
    /// as given (J-M12 is a rule); `info` is the lowering's id of the
    /// segments. The row's `aux` is 1 without interpolation. One step per
    /// operand, and the bytes of the segments.
    pub fn template<'s>(
        &mut self,
        segments: impl ExactSizeIterator<Item = &'s str>,
        mark: Mark,
        info: u32,
    ) -> J<'a> {
        let (values, facts) = self.values(mark, segments.len());
        let literal = values.is_empty();
        let mut flags = facts.of(PURITY | flag::DELAY_SAFE);
        if literal {
            flags |= flag::SUBEXPR | flag::DUPLICABLE;
        }
        let quasi = self.quasi(segments, values);
        let expr = Expression::TemplateLiteral(ArenaBox::new_in(quasi, &self.ast));
        self.attach(
            expr,
            Row {
                flags,
                kind: Kind::Template,
                aux: u8::from(literal),
                payload: info,
            },
        )
    }

    /// `tag` applied to the template of `segments` and the operands since
    /// `mark`; `info` as for [`Builder::template`]. One step per operand, and
    /// the bytes of the segments.
    pub fn tagged<'s>(
        &mut self,
        tag: J<'a>,
        segments: impl ExactSizeIterator<Item = &'s str>,
        mark: Mark,
        info: u32,
    ) -> J<'a> {
        debug_assert!(tag.row.kind != Kind::Spread, "{MISPLACED_SPREAD}");
        let (values, mut facts) = self.values(mark, segments.len());
        facts.add(tag.row);
        let flags = facts.of(PURITY);
        let quasi = self.quasi(segments, values);
        let expr =
            Expression::new_tagged_template_expression(SPAN, tag.expr, None, quasi, &self.ast);
        self.attach(
            expr,
            Row {
                flags,
                kind: Kind::Tagged,
                aux: 0,
                payload: info,
            },
        )
    }

    /// The JavaScript expression a JSON template holds; `info` is the
    /// lowering's id of the text. One node to every reader, whatever the text
    /// holds: its parts have no row and no operand is among them. O(length):
    /// the text is parsed into the arena, by `oxc_parser`, which allocates
    /// outside the arena for itself and recurses on the nesting of the text:
    /// the exception THREE_TREES 11.4, "T6c: the shaped literals", decision 7
    /// names.
    pub fn json(&mut self, text: &str, info: u32) -> J<'a> {
        let allocator = self.ast.allocator();
        let source = literal::arena_string(text, allocator);
        // The spelling of a regular expression.
        self.keep_verbatim(text);
        let mut expr = oxc_parser::Parser::new(allocator, source, oxc_span::SourceType::mjs())
            .parse_expression()
            .expect("the check of the external parsed this text");
        // A span is a position of the source map: these are of `text`.
        oxc_ast_visit::VisitMut::visit_expression(&mut NoSpans, &mut expr);
        let flags = PURITY | flag::DELAY_SAFE | flag::SUBEXPR;
        self.attach(
            expr,
            Row {
                flags,
                kind: Kind::Json,
                aux: 0,
                payload: info,
            },
        )
    }

    /// `callee.apply(null, args)`, `args` one array expression. O(1).
    pub fn flat_call(&mut self, callee: J<'a>, args: J<'a>) -> J<'a> {
        let flags = (callee.row.flags | args.row.flags) & INHERITED;
        let mut arguments = ArenaVec::with_capacity_in(2, &self.ast);
        arguments.push(Argument::from(Expression::new_null_literal(
            SPAN, &self.ast,
        )));
        arguments.push(Argument::from(args.expr));
        let apply = member(callee.expr, "apply", &self.ast);
        let expr = Expression::new_call_expression(SPAN, apply, None, arguments, false, &self.ast);
        self.attach(
            expr,
            Row {
                flags,
                kind: Kind::FlatCall,
                aux: 0,
                payload: 0,
            },
        )
    }

    /// The record left of `value` without the fields `labels`, printed as the
    /// arrow `({a: __unused0, ...__rest}) => __rest` called with it (OCaml
    /// `js_dump.ml:578`); `info` is the lowering's id of the fields. No name
    /// of the unit is in the arrow. One step per field, and the bytes of its
    /// name.
    pub fn record_rest<'s>(
        &mut self,
        value: J<'a>,
        labels: impl ExactSizeIterator<Item = &'s str>,
        info: u32,
    ) -> J<'a> {
        let mut fields = ArenaVec::with_capacity_in(labels.len(), &self.ast);
        for label in labels {
            let (key, computed) = property_key(label, &self.ast);
            let unused = BindingIdentifier::new(SPAN, "", &self.ast);
            let unused = BindingPattern::BindingIdentifier(ArenaBox::new_in(unused, &self.ast));
            fields.push(BindingProperty::new(SPAN, key, unused, false, computed, &self.ast));
        }
        self.rest_call(value, fields, info)
    }

    /// [`Builder::record_rest`] of the fields of a pattern, each given a name
    /// nobody reads. One step per field.
    pub(super) fn rest_call(&mut self, value: J<'a>, mut fields: ArenaVec<'a, BindingProperty<'a>>, info: u32) -> J<'a> {
        use std::fmt::Write;
        let flags = of_operand(value.row, 0);
        self.steps += fields.len() as u64;
        let Self { ast, text, .. } = self;
        let binding = |name| {
            let binding = BindingIdentifier::new(SPAN, name, ast);
            BindingPattern::BindingIdentifier(ArenaBox::new_in(binding, ast))
        };
        for (index, field) in fields.iter_mut().enumerate() {
            text.clear();
            write!(text, "__unused{index}").expect("writing a String cannot fail");
            field.value = binding(ast.allocator().alloc_str(text));
        }
        let rest = BindingRestElement::new(SPAN, binding("__rest"), ast);
        let pattern = ObjectPattern::new(SPAN, fields, Some(ArenaBox::new_in(rest, ast)), ast);
        let mut parameters = ArenaVec::with_capacity_in(1, ast);
        parameters.push(FormalParameter::new(
            SPAN,
            ArenaVec::new_in(ast),
            BindingPattern::ObjectPattern(ArenaBox::new_in(pattern, ast)),
            None,
            None,
            false,
            None,
            false,
            false,
            ast,
        ));
        let parameters = FormalParameters::new(
            SPAN,
            FormalParameterKind::FormalParameter,
            parameters,
            None,
            ast,
        );
        let arrow = Expression::new_arrow_function_expression(
            SPAN,
            false,
            None,
            ArenaBox::new_in(parameters, ast),
            None,
            ArrowFunctionBody::from(identifier("__rest", ast)),
            ast,
        );
        let mut arguments = ArenaVec::with_capacity_in(1, ast);
        arguments.push(Argument::from(value.expr));
        let expr = Expression::new_call_expression(SPAN, arrow, None, arguments, false, ast);
        self.attach(
            expr,
            Row {
                flags,
                kind: Kind::RecordRest,
                aux: 0,
                payload: info,
            },
        )
    }

    /// The number of operands of a node, the omitted ones counted: as many as
    /// its constructor was given. O(1). Panics on a function literal and on a
    /// JSX element.
    pub fn arity(&self, expr: &Expression<'a>) -> usize {
        let row = self.row(expr);
        match (row.kind, expr) {
            (Kind::BlockLit, Expression::ObjectExpression(node)) => {
                let shape = self.shape(row);
                node.properties.len() - usize::from(shape.leading + shape.trailing)
                    + shape.omitted as usize
            }
            (Kind::Array | Kind::BlockLit, Expression::ArrayExpression(node)) => {
                node.elements.len()
            }
            (Kind::Object, Expression::ObjectExpression(node)) => node.properties.len(),
            (Kind::Template, Expression::TemplateLiteral(node)) => node.expressions.len(),
            (Kind::Tagged, Expression::TaggedTemplateExpression(node)) => {
                1 + node.quasi.expressions.len()
            }
            (Kind::Optional | Kind::Spread | Kind::Await | Kind::RecordRest, _) => 1,
            (Kind::FlatCall | Kind::Bin | Kind::In | Kind::StrAppend | Kind::Seq | Kind::Index, _) => 2,
            (Kind::Cond, _) => 3,
            (Kind::Not | Kind::Bnot | Kind::Typeof | Kind::IsNullish | Kind::Dot | Kind::Length, _) => 1,
            // The unit value, the one argument, is not written.
            (Kind::Call, Expression::CallExpression(node)) => 1 + node.arguments.len() + usize::from(row.aux),
            (Kind::New, Expression::NewExpression(node)) => 1 + node.arguments.len(),
            (
                Kind::Var
                | Kind::Named
                | Kind::Qualified
                | Kind::Number
                | Kind::Str
                | Kind::Bool
                | Kind::Null
                | Kind::Undefined
                | Kind::Raw
                | Kind::Json,
                _,
            ) => 0,
            (kind, _) => panic!("the operands of a {kind:?}"),
        }
    }

    /// The property that holds operand `index` of the block literal of the row
    /// `row`, an object; for one that is not written whether it is the unit
    /// value. O(log of the operands not written).
    pub(super) fn property_of(&self, row: Row, index: usize) -> Result<usize, bool> {
        let shape = self.shape(row);
        let run = &self.omitted[shape.omitted_at as usize..][..shape.omitted as usize];
        match run.binary_search_by_key(&index, |omitted| omitted.0 as usize >> 1) {
            Ok(at) => Err(run[at].0 & 1 == 1),
            Err(before) => Ok(usize::from(shape.leading) + index - before),
        }
    }

    /// Operand `index` of a node, where it is, in the order
    /// its constructor was given them. O(1), and for a block O(log of the
    /// operands it leaves out). Panics as [`Builder::arity`] does and on an
    /// index that is not below it.
    pub fn operand<'r>(&self, expr: &'r Expression<'a>, index: usize) -> Operand<'r, 'a> {
        let row = self.row(expr);
        assert!(
            index < self.arity(expr),
            "operand {index} of a {:?}",
            row.kind
        );
        Operand::Node(match (row.kind, expr) {
            (Kind::BlockLit, Expression::ObjectExpression(node)) => {
                match self.property_of(row, index) {
                    Ok(at) => property_value(&node.properties[at]),
                    Err(unit) => return Operand::Undefined { unit },
                }
            }
            (_, Expression::ObjectExpression(node)) => property_value(&node.properties[index]),
            (_, Expression::ArrayExpression(node)) => element_value(&node.elements[index]),
            (_, Expression::TemplateLiteral(node)) => &node.expressions[index],
            (_, Expression::TaggedTemplateExpression(node)) => match index.checked_sub(1) {
                None => &node.tag,
                Some(value) => &node.quasi.expressions[value],
            },
            (_, Expression::ParenthesizedExpression(node)) => &node.expression,
            (_, Expression::AwaitExpression(node)) => &node.argument,
            (Kind::Optional | Kind::RecordRest, Expression::CallExpression(node)) => {
                match node.arguments.first() {
                    Some(value) => argument_value(value),
                    None => return Operand::Undefined { unit: true },
                }
            }
            (Kind::Call, Expression::CallExpression(node)) => match index.checked_sub(1) {
                None => &node.callee,
                Some(at) => match node.arguments.get(at) {
                    Some(value) => argument_value(value),
                    None => return Operand::Undefined { unit: true },
                },
            },
            (_, Expression::NewExpression(node)) => match index.checked_sub(1) {
                None => &node.callee,
                Some(at) => argument_value(&node.arguments[at]),
            },
            (_, Expression::UnaryExpression(node)) => &node.argument,
            (_, Expression::BinaryExpression(node)) => [&node.left, &node.right][index],
            (_, Expression::LogicalExpression(node)) => [&node.left, &node.right][index],
            (_, Expression::ConditionalExpression(node)) => [&node.test, &node.consequent, &node.alternate][index],
            (_, Expression::SequenceExpression(node)) => &node.expressions[index],
            (_, Expression::StaticMemberExpression(node)) => &node.object,
            (_, Expression::ComputedMemberExpression(node)) => [&node.object, &node.expression][index],
            (_, Expression::AssignmentExpression(node)) => match index {
                0 => return Operand::Written(&node.left),
                _ => &node.right,
            },
            // `callee.apply(null, args)`.
            (_, Expression::CallExpression(node)) => match index {
                0 => callee(&node.callee).expect("the callee of a flat call"),
                _ => argument_value(&node.arguments[1]),
            },
            _ => unreachable!("a form no constructor of this file makes"),
        })
    }
}

#[cfg(test)]
#[path = "builder_shape_tests.rs"]
mod tests;
