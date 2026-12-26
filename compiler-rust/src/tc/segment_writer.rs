//! The rows of a segment while they are written: strings, metadata rows,
//! export tables, and the roots of its items' types. Whoever publishes a unit
//! writes through this one [`Writer`], so that two producers cannot number,
//! sort or root an item differently. What it is given is already text, rows
//! and nodes: it reads neither checker.

use super::graph::{GENERIC, Graph, NONE, Node, TUPLE, Ty};
use super::publish::publish;
use super::segment::*;
use super::template::{Child, RELATIVE, child};
use crate::attribute_payload::AttributePayload;
use crate::binary_ast::marshal::MarshalFragment;
use crate::fast_hash::FastState;
use crate::types::external_ffi_types as ffi;
use crate::types::variant_runtime::{
    Block, BlockType, ClassName, ConstructorCase, Instance, Layout, LiteralTag, TaggedBlock,
    ValueShape,
};
use std::hash::BuildHasher;

/// O(1): a node head; arities need 24 bits.
pub(crate) fn head(tag: u32, arity: usize) -> u32 {
    let arity = u32::try_from(arity)
        .ok()
        .filter(|arity| *arity < 1 << 24)
        .expect("descriptor arity limit");
    tag | arity << 8
}

/// Amortized O(1): append a row and return its index. Indices stay below
/// bit 31, which `FUNCTOR_SCOPE` and `EXTENSION_PAYLOAD` use.
pub(crate) fn push<T>(pool: &mut Vec<T>, row: T) -> u32 {
    let index = pool.len();
    assert!(index < 1 << 31, "segment row limit");
    pool.push(row);
    index as u32
}

/// O(1): the length of a pool tail as a range length.
pub(crate) fn tail(len: usize, start: u32) -> Range {
    Range {
        start,
        len: len as u32 - start,
    }
}

macro_rules! rows {
    ($($field:ident: $ty:ty),* $(,)?) => {
        /// The segment's cold pools while they are written.
        #[derive(Default)]
        pub(crate) struct Rows {
            $(pub(crate) $field: Vec<$ty>,)*
            pub(crate) type_declarations: Vec<TypeDecl>,
            pub(crate) members: Vec<MemberDecl>,
        }

        impl Rows {
            /// O(total pool bytes) in the worst case: at most one shrink per pool.
            fn into_pools(self, unit: UnitRow) -> (SignaturePools, Box<[TypeDecl]>, Box<[MemberDecl]>) {
                (
                    SignaturePools {
                        unit: Some(unit),
                        $($field: self.$field.into_boxed_slice(),)*
                        roots: Box::default(),
                    },
                    self.type_declarations.into_boxed_slice(),
                    self.members.into_boxed_slice(),
                )
            }
        }
    };
}

rows!(
    bytes: u8, strings: Range, ranges: Range, indices: u32, identifiers: IdentRow,
    paths: PathRow, longidents: LongidentRow, ordered_items: SignatureItemRow,
    signatures: Range, values: ValueRow, modules: ModuleRow, module_types: ModuleTypeRow,
    type_details: TypeDetailsRow, inlined_records: InlinedRecordRow,
    record_representations: RecordRepresentationRow, labels: LabelRow,
    constructor_arguments: ConstructorArgumentsRow, constructors: ConstructorRow,
    extensions: ExtensionRow, block_types: BlockTypeRow, shapes: ShapeRow,
    literals: LiteralRow, layouts: LayoutRow, runtime_constructors: RuntimeConstructorRow,
    attributes: AttributeRow, attribute_payloads: AttributePayloadRow,
    semantic_strings: SemanticStringRow, deprecations: DeprecatedRow,
    string_pairs: StringPair, string_int_pairs: StringIntPair,
    marshal_fragments: MarshalFragmentRow, primitives: PrimitiveRow,
    constant_arguments: ConstantArgumentRow, ffi_attributes: FfiAttributeRow,
    ffi_params: FfiParamRow, ffi: FfiRow, external_declarations: ExternalDeclRow,
    external_modules: ExternalModuleRow, inline_constants: InlineConstantRow,
    variants: VariantRow, row_fields: RowFieldRow, packages: PackageRow, variance: u8,
    locations: LocationRow, descriptor_extras: ExtraDescriptor, mutabilities: bool,
);

/// One name of a signature's export table before sorting.
#[derive(Clone, Copy)]
pub(crate) struct Export {
    table: u32,
    name: u32,
    payload: u32,
    order: u32,
    kind: ExportKind,
}

/// See the module. Allocated once a unit.
#[derive(Default)]
pub(crate) struct Writer {
    pub(crate) rows: Rows,
    /// `Rows::strings` by content: a text has no dense index here.
    strings: hashbrown::HashTable<u32>,
    /// Every scheme root, numbered as `SignaturePools::roots`.
    roots: Vec<Ty>,
    /// Each item's range of `roots`, for items with at least one root.
    schemes: Vec<Range>,
    exports: Vec<Export>,
}

impl Writer {
    /// Amortized O(length): the index of a distinct string. One hash and one
    /// probe; the bytes are copied the first time.
    pub(crate) fn string(&mut self, text: &str) -> u32 {
        let wanted = text.as_bytes();
        let hash = FastState.hash_one(wanted);
        let Rows { bytes, strings, .. } = &mut self.rows;
        let known = |bytes: &[u8], range: Range| {
            FastState.hash_one(&bytes[range.start as usize..(range.start + range.len) as usize])
        };
        let found = self.strings.find(hash, |&index| {
            let Range { start, len } = strings[index as usize];
            &bytes[start as usize..(start + len) as usize] == wanted
        });
        if let Some(&index) = found {
            return index;
        }
        let start = u32::try_from(bytes.len()).expect("segment string bytes limit");
        bytes.extend_from_slice(wanted);
        let len = u32::try_from(wanted.len()).expect("segment string length limit");
        let index = push(strings, Range { start, len });
        self.strings
            .insert_unique(hash, index, |&index| known(bytes, strings[index as usize]));
        index
    }

    /// Amortized O(length); NONE for none.
    pub(crate) fn opt_string(&mut self, text: Option<&str>) -> u32 {
        match text {
            Some(text) => self.string(text),
            None => NONE,
        }
    }

    /// Amortized O(strings): a contiguous range of `indices`, each a string.
    pub(crate) fn string_list(&mut self, texts: &[String]) -> Range {
        let start = self.rows.indices.len() as u32;
        for text in texts {
            let index = self.string(text);
            self.rows.indices.push(index);
        }
        tail(self.rows.indices.len(), start)
    }

    /// Amortized O(names): a contiguous range of `indices`, a module
    /// (`NONE` for a global) and a path for each class name.
    fn class_names(&mut self, names: &[ClassName]) -> Range {
        let start = self.rows.indices.len() as u32;
        for name in names {
            let module = self.opt_string(name.module_.as_deref());
            self.rows.indices.push(module);
            let path = self.string(&name.path);
            self.rows.indices.push(path);
        }
        tail(self.rows.indices.len(), start)
    }

    /// O(ancestors).
    pub(crate) fn block_type(&mut self, block_type: &BlockType) -> u32 {
        let row = match block_type {
            BlockType::Number => BlockTypeRow::Number,
            BlockType::String => BlockTypeRow::String,
            BlockType::Bigint => BlockTypeRow::Bigint,
            BlockType::Boolean => BlockTypeRow::Boolean,
            BlockType::Instance(Instance::Array(_)) => BlockTypeRow::Array,
            BlockType::Instance(Instance::Class {
                name, ancestors, ..
            }) => BlockTypeRow::Class {
                module: self.opt_string(name.module_.as_deref()),
                name: self.string(&name.path),
                ancestors: self.class_names(ancestors),
            },
            BlockType::Symbol => BlockTypeRow::Symbol,
            BlockType::Function => BlockTypeRow::Function,
            BlockType::Object => BlockTypeRow::Object,
            BlockType::Unknown => BlockTypeRow::Unknown,
        };
        push(&mut self.rows.block_types, row)
    }

    /// O(ancestors).
    pub(crate) fn shape(&mut self, shape: &ValueShape) -> u32 {
        let row = match shape {
            ValueShape::Unstated => ShapeRow::Unstated,
            ValueShape::NeverUndefined => ShapeRow::NeverUndefined,
            ValueShape::RecognizedAs(shape) => {
                ShapeRow::Recognized(self.block_type(&shape.block_type))
            }
        };
        push(&mut self.rows.shapes, row)
    }

    /// O(1).
    pub(crate) fn literal(&mut self, literal: &LiteralTag) -> u32 {
        let row = match literal {
            LiteralTag::String(text) => LiteralRow::String(self.string(text)),
            LiteralTag::Int(value) => LiteralRow::Int(*value),
            LiteralTag::Float(text) => LiteralRow::Float(self.string(text)),
            LiteralTag::BigInt(text) => LiteralRow::BigInt(self.string(text)),
            LiteralTag::Bool(value) => LiteralRow::Bool(*value),
            LiteralTag::Null => LiteralRow::Null,
            LiteralTag::Undefined => LiteralRow::Undefined,
        };
        push(&mut self.rows.literals, row)
    }

    /// O(constructors): the layout of a variant.
    pub(crate) fn layout(&mut self, layout: &Layout) -> u32 {
        let start = self.rows.runtime_constructors.len() as u32;
        for case in &layout.constructors {
            let row = match case {
                ConstructorCase::Constant(tag) => RuntimeConstructorRow::Constant {
                    name: self.string(tag.name.as_str()),
                    literal: self.literal(&tag.literal),
                },
                ConstructorCase::Block(Block::Tagged(TaggedBlock { tag, tag_name })) => {
                    RuntimeConstructorRow::Tagged {
                        name: self.string(tag.name.as_str()),
                        literal: self.literal(&tag.literal),
                        tag_name: self.opt_string(tag_name.as_deref()),
                    }
                }
                ConstructorCase::Block(Block::Untagged { tag, block_type }) => {
                    RuntimeConstructorRow::Untagged {
                        name: self.string(tag.name.as_str()),
                        literal: self.literal(&tag.literal),
                        block_type: self.block_type(block_type),
                    }
                }
            };
            self.rows.runtime_constructors.push(row);
        }
        let row = LayoutRow {
            constructors: tail(self.rows.runtime_constructors.len(), start),
            tag_name: self.opt_string(layout.matching_facts.tag_name.as_deref()),
            unboxed: layout.unboxed,
        };
        push(&mut self.rows.layouts, row)
    }

    /// Amortized O(pairs).
    pub(crate) fn string_pairs(&mut self, pairs: &[(String, String)]) -> Range {
        let start = self.rows.string_pairs.len() as u32;
        for (first, second) in pairs {
            let row = StringPair {
                first: self.string(first),
                second: self.string(second),
            };
            self.rows.string_pairs.push(row);
        }
        tail(self.rows.string_pairs.len(), start)
    }

    /// O(payload size). `loc` is the row of the one location a payload can
    /// have, a string that does not decode; [`NONE`] when it has none.
    pub(crate) fn attribute_payload<L>(&mut self, payload: &AttributePayload<L>, loc: u32) -> u32 {
        let row = match payload {
            AttributePayload::Empty => AttributePayloadRow::Empty,
            AttributePayload::Str(text) => AttributePayloadRow::Str(self.string(text)),
            AttributePayload::Int(value) => AttributePayloadRow::Int(*value),
            AttributePayload::IntLiteral(text) => {
                AttributePayloadRow::IntLiteral(self.string(text))
            }
            AttributePayload::Float(text) => AttributePayloadRow::Float(self.string(text)),
            AttributePayload::BigInt(text) => AttributePayloadRow::BigInt(self.string(text)),
            AttributePayload::Bool(value) => AttributePayloadRow::Bool(*value),
            AttributePayload::Ident(text) => AttributePayloadRow::Ident(self.string(text)),
            AttributePayload::Deprecated {
                reason,
                can_be_automigrated,
                migrate,
                migrate_in_pipe_chain,
            } => {
                let reason = match reason {
                    Ok(None) => SemanticStringValue::Missing,
                    Ok(Some(text)) => SemanticStringValue::Valid(self.string(text)),
                    Err(_) => SemanticStringValue::Invalid(loc),
                };
                let row = DeprecatedRow {
                    reason,
                    migrate: self.fragment(migrate.as_ref()),
                    migrate_in_pipe_chain: self.fragment(migrate_in_pipe_chain.as_ref()),
                    can_be_automigrated: *can_be_automigrated,
                };
                AttributePayloadRow::Deprecated(push(&mut self.rows.deprecations, row))
            }
            AttributePayload::Structure(pairs) => {
                AttributePayloadRow::Structure(self.string_pairs(pairs))
            }
            AttributePayload::SemanticString(payload) => {
                let value = match &payload.semantic {
                    Ok(text) => SemanticStringValue::Valid(self.string(text)),
                    Err(_) => SemanticStringValue::Invalid(loc),
                };
                let row = SemanticStringRow {
                    value,
                    braces: payload.braces,
                    template: payload.template,
                };
                AttributePayloadRow::SemanticString(push(&mut self.rows.semantic_strings, row))
            }
            AttributePayload::StrTuple(texts) => {
                AttributePayloadRow::StrTuple(self.string_list(texts))
            }
        };
        push(&mut self.rows.attribute_payloads, row)
    }

    /// The payload `row` of another segment, as [`Writer::attribute_payload`] writes
    /// it; `loc` is that of [`Segment::invalid_text`] here. O(its size). (R6e)
    pub(crate) fn copied_payload(&mut self, from: &Segment, row: u32, loc: u32) -> u32 {
        use AttributePayloadRow as Row;
        let pools = &from.signature;
        let semantic = |writer: &mut Writer, value| match value {
            SemanticStringValue::Missing => SemanticStringValue::Missing,
            SemanticStringValue::Valid(text) => {
                SemanticStringValue::Valid(writer.string(from.text(text)))
            }
            SemanticStringValue::Invalid(_) => SemanticStringValue::Invalid(loc),
        };
        let row = match pools.attribute_payloads[row as usize] {
            row @ (Row::Empty | Row::Int(_) | Row::Bool(_)) => row,
            Row::Str(text) => Row::Str(self.string(from.text(text))),
            Row::IntLiteral(text) => Row::IntLiteral(self.string(from.text(text))),
            Row::Float(text) => Row::Float(self.string(from.text(text))),
            Row::BigInt(text) => Row::BigInt(self.string(from.text(text))),
            Row::Ident(text) => Row::Ident(self.string(from.text(text))),
            Row::Deprecated(row) => {
                let row = pools.deprecations[row as usize];
                let row = DeprecatedRow {
                    reason: semantic(self, row.reason),
                    migrate: self.copied_fragment(from, row.migrate),
                    migrate_in_pipe_chain: self.copied_fragment(from, row.migrate_in_pipe_chain),
                    can_be_automigrated: row.can_be_automigrated,
                };
                Row::Deprecated(push(&mut self.rows.deprecations, row))
            }
            Row::Structure(pairs) => {
                let start = self.rows.string_pairs.len() as u32;
                for at in pairs.start..pairs.start + pairs.len {
                    let pair = pools.string_pairs[at as usize];
                    let row = StringPair {
                        first: self.string(from.text(pair.first)),
                        second: self.string(from.text(pair.second)),
                    };
                    self.rows.string_pairs.push(row);
                }
                Row::Structure(tail(self.rows.string_pairs.len(), start))
            }
            Row::SemanticString(row) => {
                let row = pools.semantic_strings[row as usize];
                let row = SemanticStringRow {
                    value: semantic(self, row.value),
                    ..row
                };
                Row::SemanticString(push(&mut self.rows.semantic_strings, row))
            }
            Row::StrTuple(texts) => {
                let texts: Vec<String> = pools.indices
                    [texts.start as usize..(texts.start + texts.len) as usize]
                    .iter()
                    .map(|&text| from.text(text).to_owned())
                    .collect();
                Row::StrTuple(self.string_list(&texts))
            }
        };
        push(&mut self.rows.attribute_payloads, row)
    }

    /// [`Writer::fragment`] of another segment's row.
    fn copied_fragment(&mut self, from: &Segment, row: u32) -> u32 {
        if row == NONE {
            return NONE;
        }
        let row = from.signature.marshal_fragments[row as usize];
        let bytes = row.bytes.start as usize..(row.bytes.start + row.bytes.len) as usize;
        let start = u32::try_from(self.rows.bytes.len()).expect("segment byte limit");
        self.rows
            .bytes
            .extend_from_slice(&from.signature.bytes[bytes]);
        let row = MarshalFragmentRow {
            bytes: tail(self.rows.bytes.len(), start),
            ..row
        };
        push(&mut self.rows.marshal_fragments, row)
    }

    /// The location `row` of another segment, which names that unit's file. O(1). (R6e)
    pub(crate) fn copied_location(&mut self, from: &Segment, row: u32) -> u32 {
        let row = from.signature.locations[row as usize];
        let mut position = |position: PositionRow| PositionRow {
            filename: match position.filename {
                NONE => NONE,
                text => self.string(from.text(text)),
            },
            ..position
        };
        let row = LocationRow {
            start: position(row.start),
            end: position(row.end),
            ..row
        };
        push(&mut self.rows.locations, row)
    }

    /// O(fragment bytes); NONE for none.
    fn fragment(&mut self, fragment: Option<&MarshalFragment>) -> u32 {
        let Some(fragment) = fragment else {
            return NONE;
        };
        let start = u32::try_from(self.rows.bytes.len()).expect("segment byte limit");
        self.rows.bytes.extend_from_slice(&fragment.bytes);
        let row = MarshalFragmentRow {
            bytes: tail(self.rows.bytes.len(), start),
            objects: fragment.objects,
            size_32: fragment.size_32,
            size_64: fragment.size_64,
        };
        push(&mut self.rows.marshal_fragments, row)
    }

    /// O(parameters and their descriptions).
    pub(crate) fn ffi(&mut self, external: &ffi::ExternalFfi) -> u32 {
        let start = self.rows.ffi_params.len() as u32;
        let row = match external {
            ffi::ExternalFfi::FfiBs(params, return_wrapper, declaration) => {
                for param in params {
                    let row = FfiParamRow {
                        attribute: self.ffi_attribute(&param.arg_type),
                        label: match param.arg_label {
                            ffi::LabelNoname::ArgLabel => FfiLabelRow::Labelled,
                            ffi::LabelNoname::ArgEmpty => FfiLabelRow::Positional,
                            ffi::LabelNoname::ArgOptional => FfiLabelRow::Optional,
                        },
                    };
                    self.rows.ffi_params.push(row);
                }
                let params = tail(self.rows.ffi_params.len(), start);
                FfiRow::Call {
                    params,
                    declaration: self.external_declaration(declaration),
                    return_wrapper: match return_wrapper {
                        ffi::ReturnWrapper::ReturnUnset => ReturnWrapperRow::Unset,
                        ffi::ReturnWrapper::ReturnIdentity => ReturnWrapperRow::Identity,
                        ffi::ReturnWrapper::ReturnNullToOpt => ReturnWrapperRow::NullToOption,
                        ffi::ReturnWrapper::ReturnNullUndefinedToOpt => {
                            ReturnWrapperRow::NullUndefinedToOption
                        }
                    },
                }
            }
            ffi::ExternalFfi::FfiObjCreate(params) => {
                for param in params {
                    let label = match &param.obj_arg_label {
                        ffi::Label::ObjEmpty => FfiLabelRow::ObjectEmpty,
                        ffi::Label::ObjLabel { name } => {
                            FfiLabelRow::ObjectLabel(self.string(name))
                        }
                        ffi::Label::ObjOptional {
                            name,
                            for_sure_no_nested_option,
                        } => FfiLabelRow::ObjectOptional {
                            name: self.string(name),
                            no_nested_option: *for_sure_no_nested_option,
                        },
                    };
                    let row = FfiParamRow {
                        attribute: self.ffi_attribute(&param.obj_arg_type),
                        label,
                    };
                    self.rows.ffi_params.push(row);
                }
                FfiRow::Object(tail(self.rows.ffi_params.len(), start))
            }
        };
        push(&mut self.rows.ffi, row)
    }

    /// O(the description's pairs).
    fn ffi_attribute(&mut self, attribute: &ffi::Attr) -> u32 {
        let row = match attribute {
            ffi::Attr::PolyVarString { descr } => {
                FfiAttributeRow::PolyVarString(self.string_pairs(descr))
            }
            ffi::Attr::PolyVar { descr } => FfiAttributeRow::PolyVar(match descr {
                Some(descr) => {
                    let range = self.string_pairs(descr);
                    push(&mut self.rows.ranges, range)
                }
                None => NONE,
            }),
            ffi::Attr::Int(cases) => {
                let start = self.rows.string_int_pairs.len() as u32;
                for (name, value) in cases {
                    let row = StringIntPair {
                        name: self.string(name),
                        value: *value,
                    };
                    self.rows.string_int_pairs.push(row);
                }
                FfiAttributeRow::Int(tail(self.rows.string_int_pairs.len(), start))
            }
            ffi::Attr::ArgCst(constant) => {
                let row = match constant {
                    ffi::Cst::ArgIntLit(value) => ConstantArgumentRow::Int(*value),
                    ffi::Cst::ArgStringLit(text) => ConstantArgumentRow::String(self.string(text)),
                    ffi::Cst::ArgJsonLit(text) => ConstantArgumentRow::Json(self.string(text)),
                };
                FfiAttributeRow::Constant(push(&mut self.rows.constant_arguments, row))
            }
            ffi::Attr::ExternUnit => FfiAttributeRow::Unit,
            ffi::Attr::Nothing => FfiAttributeRow::Nothing,
            ffi::Attr::Ignore => FfiAttributeRow::Ignore,
            ffi::Attr::Unwrap => FfiAttributeRow::Unwrap,
        };
        push(&mut self.rows.ffi_attributes, row)
    }

    /// O(scopes and import attributes).
    fn external_declaration(&mut self, declaration: &ffi::ExternalDecl) -> u32 {
        let kind = match &declaration.kind {
            ffi::DeclKind::DeclVal { name } => ExternalKindRow::Value(self.string(name)),
            ffi::DeclKind::DeclSend { name } => ExternalKindRow::Send(self.string(name)),
            ffi::DeclKind::DeclNew { name } => ExternalKindRow::New(self.string(name)),
            ffi::DeclKind::DeclGet { name } => ExternalKindRow::Get(self.string(name)),
            ffi::DeclKind::DeclSet { name } => ExternalKindRow::Set(self.string(name)),
            ffi::DeclKind::DeclGetIndex => ExternalKindRow::GetIndex,
            ffi::DeclKind::DeclSetIndex => ExternalKindRow::SetIndex,
        };
        let module = match &declaration.module_ {
            None => ModuleSourceRow::Absent,
            Some(ffi::ModuleSource::ModuleItself) => ModuleSourceRow::Itself,
            Some(ffi::ModuleSource::ModuleNamed(module)) => {
                let import_attributes = match &module.import_attributes {
                    Some(pairs) => {
                        let range = self.string_pairs(pairs);
                        push(&mut self.rows.ranges, range)
                    }
                    None => NONE,
                };
                let row = ExternalModuleRow {
                    bundle: self.string(&module.bundle),
                    binding_hint: match &module.module_bind_name {
                        ffi::ModuleBindName::PhintName(name) => self.string(name),
                        ffi::ModuleBindName::PhintNothing => NONE,
                    },
                    import_attributes,
                };
                ModuleSourceRow::Named(push(&mut self.rows.external_modules, row))
            }
        };
        let row = ExternalDeclRow {
            kind,
            module,
            scopes: self.string_list(&declaration.scopes),
            effective_arity: declaration.effective_arity,
            variadic: declaration.variadic,
        };
        push(&mut self.rows.external_declarations, row)
    }

    /// O(1).
    pub(crate) fn inline_constant(&mut self, constant: &ffi::InlineConst) -> u32 {
        let row = match constant {
            ffi::InlineConst::ConstString(text) => InlineConstantRow::String(self.string(text)),
            ffi::InlineConst::ConstBool(value) => InlineConstantRow::Bool(*value),
            ffi::InlineConst::ConstInt(value) => InlineConstantRow::Int(*value),
            ffi::InlineConst::ConstBigint { positive, digits } => InlineConstantRow::Bigint {
                positive: *positive,
                digits: self.string(digits),
            },
            ffi::InlineConst::ConstFloat(text) => InlineConstantRow::Float(self.string(text)),
        };
        push(&mut self.rows.inline_constants, row)
    }

    /// Amortized O(1): a root of the current item.
    pub(crate) fn root(&mut self, ty: Ty) -> u32 {
        push(&mut self.roots, ty)
    }

    /// O(1): how many roots there are: where the next item's start.
    pub(crate) fn root_count(&self) -> u32 {
        self.roots.len() as u32
    }

    /// Amortized O(1): the roots from `first` on are one item's, its scheme.
    /// An item without a root has none.
    pub(crate) fn close_scheme(&mut self, first: u32) {
        let roots = tail(self.roots.len(), first);
        if roots.len != 0 {
            self.schemes.push(roots);
        }
    }

    /// Amortized O(1).
    pub(crate) fn export(
        &mut self,
        table: u32,
        name: &str,
        kind: ExportKind,
        payload: u32,
        order: u32,
    ) {
        let name = self.string(name);
        self.exports.push(Export {
            table,
            name,
            payload,
            order,
            kind,
        });
    }

    /// O(exports · log exports): each signature's table sorted by name and
    /// namespace, the latest of one name and namespace kept. Of constructors
    /// and labels all are, the latest first (`add_to_tbl`,
    /// compiler/ml/env.ml:1633-1635): the type picks among them.
    fn export_tables(&mut self) -> (Vec<ExportItem>, Vec<ChildTable>) {
        let mut exports = std::mem::take(&mut self.exports);
        exports.sort_unstable_by_key(|export| {
            (
                export.table,
                export.name,
                export.kind as u8,
                std::cmp::Reverse(export.order),
            )
        });
        exports.dedup_by(|export, kept| {
            let member = matches!(export.kind, ExportKind::Constructor | ExportKind::Label);
            let key = |export: &Export| (export.table, export.name, export.kind as u8);
            !member && key(export) == key(kept)
        });
        let mut children = vec![ChildTable::default(); self.rows.signatures.len()];
        let mut items = Vec::with_capacity(exports.len());
        for export in &exports {
            let table = &mut children[export.table as usize];
            if table.len == 0 {
                table.start = items.len() as u32;
            }
            table.len += 1;
            items.push(ExportItem {
                name: export.name,
                payload: export.payload,
                kind: export.kind,
            });
        }
        (items, children)
    }

    /// The segment of the unit whose types are `graph`'s. The cost of
    /// [`publish`], O(exports · log exports), O(roots), and at most one shrink
    /// a pool.
    pub(crate) fn finish(mut self, mut graph: Graph, unit: UnitRow, digest: [u8; 32]) -> Segment {
        let (items, children) = self.export_tables();
        let publish_roots = scheme_roots(&mut graph, &self.roots, &self.schemes);
        let (signature, type_declarations, members) = self.rows.into_pools(unit);
        let segment = Segment {
            type_declarations,
            members,
            items: items.into_boxed_slice(),
            children: children.into_boxed_slice(),
            digest,
            signature,
            ..Segment::default()
        };
        let mut segment = publish(graph, &publish_roots, segment);
        segment.signature.roots = resolve_roots(&segment, &self.schemes, self.roots.len());
        segment
    }
}

/// O(schemes + roots of multi-root schemes). One publication root per item:
/// the item's only root, or a new generic tuple of its roots.
fn scheme_roots(graph: &mut Graph, roots: &[Ty], schemes: &[Range]) -> Vec<Ty> {
    let mut out = Vec::with_capacity(schemes.len());
    for scheme in schemes {
        let item = &roots[scheme.start as usize..(scheme.start + scheme.len) as usize];
        if let [root] = item {
            out.push(*root);
            continue;
        }
        let b = graph.lists.len() as u32;
        graph.lists.extend_from_slice(item);
        out.push(graph.push(Node {
            head: head(TUPLE, item.len()),
            level: GENERIC,
            a: 0,
            b,
        }));
    }
    out
}

/// O(templates + roots). Name every root by its item's template: a
/// synthetic tuple is captured first, so its list is the first of its
/// template's lists, which follow each other in template order.
fn resolve_roots(segment: &Segment, schemes: &[Range], count: usize) -> Box<[SchemeRoot]> {
    let mut out = vec![
        SchemeRoot {
            template: NONE,
            ty: Ty(NONE)
        };
        count
    ];
    let mut lists = 0usize;
    for (index, scheme) in schemes.iter().enumerate() {
        let template = segment.templates[index];
        let target = &mut out[scheme.start as usize..(scheme.start + scheme.len) as usize];
        let template_index = index as u32;
        if scheme.len == 1 {
            let ty = if template.node_len == 0 {
                Ty(template.nodes)
            } else {
                Ty(RELATIVE)
            };
            target[0] = SchemeRoot {
                template: template_index,
                ty,
            };
        } else {
            let root = segment.template_nodes[template.nodes as usize];
            assert!(template.node_len != 0 && root.b == 0 && root.arity() == scheme.len);
            for (k, slot) in target.iter_mut().enumerate() {
                let reference = segment.template_lists[lists + k];
                let ty = match child(reference) {
                    Child::Own(_) => reference,
                    Child::Shared(row) => row.node(&segment.template_externals),
                };
                *slot = SchemeRoot {
                    template: template_index,
                    ty,
                };
            }
        }
        lists += template.list_len as usize;
    }
    debug_assert_eq!(lists, segment.template_lists.len());
    out.into_boxed_slice()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<Export>(), 20);
    }
}
