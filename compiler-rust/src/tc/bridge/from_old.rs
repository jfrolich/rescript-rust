//! An old published unit (the world's frozen `SharedGraph` with its
//! signature) as a [`Segment`], published through [`crate::tc::publish::publish`].
//!
//! # Encoding
//!
//! Type nodes. Old node `i` (its offset from the graph's base,
//! `SharedGraph::node_offset`) becomes graph node `Ty(i)` before publication:
//! one linear pass, each old node read once, no recursion and no forwarding
//! table. Levels are kept (`GENERIC_LEVEL` is `graph::GENERIC`).
//!
//! - `Tvar(name)`: `VAR`, `a` the name string or NONE, `b` 0.
//! - `Tlink(t)`: `LINK` to `t`; publication follows it, as `repr` does.
//! - `Tarrow`: `ARROW`, `a` the result, `b` the first `Param`. A parameter's
//!   label is NONE (`Nolabel`) or `name << 1 | optional` with `name` a string;
//!   its `loc` a `locations` row, NONE for `Nolabel`.
//! - `Ttuple`: `TUPLE`. `Tconstr`: `CONSTR`, `a` a `paths` row, list slot 0 the
//!   empty abbreviation memo (NONE), then the arguments.
//! - Every other descriptor is `TUPLE | segment::EXTENDED` (see
//!   [`ExtraDescriptor`]): `a` indexes `descriptor_extras`, the children are
//!   the node's ordinary list slots, and payload rows name them by slot
//!   relative to the node's list start, so templates relocate them unchanged.
//!   `Tvariant` slots are, in order, each row field's types, then `row_more`,
//!   then the row name's arguments; `Tpackage` slots are its arguments.
//!
//! Schemes. Every signature item, nested ones included, is one scheme: the
//! types its declaration holds (a value's type; a type's parameters,
//! manifest, label and constructor types, inlined records; an extension's
//! parameters, arguments and result) are its roots, in that order, and are
//! numbered consecutively in `SignaturePools::roots`. Rows refer to them by
//! root index. An item with one root publishes that root; an item with more
//! publishes a synthetic generic `TUPLE` of them, which is node 0 of its
//! template and is named by no root. Every root then names a node of the
//! item's template, so equal positions across fields stay one node, while
//! non-generic nodes are shared across items.
//!
//! Metadata. Strings are one byte pool with a range per distinct string.
//! Paths are rows deduplicated by the interned path node. Identifiers keep
//! name, stamp and flags; their scope is `segment::IdentRow::scope`. Every
//! other declaration field has its row in [`SignaturePools`]:
//!
//! - `signatures[0]` is the unit's signature; `children[i]` is the sorted
//!   export table of `signatures[i]`. Export names are segment string
//!   indices; a later item hides an earlier one of the same name and kind.
//!   A value's payload is a `values` row, a type's a `type_declarations` row,
//!   a constructor's or label's a `members` row (an extension constructor's
//!   `extensions` row with `EXTENSION_PAYLOAD`), a module's or module type's
//!   a `modules` row.
//! - `ordered_items` rows: `declaration` is a `values`, `type_declarations`,
//!   `extensions` or `modules` row by kind (NONE for classes).
//! - `type_details[i]` is the cold half of `type_declarations[i]`.
//!   `TypeDecl::params` is the first parameter root, `manifest` a root, and
//!   `members` the record's labels or the variant's constructors as
//!   `MemberDecl { name, args: labels or constructors row, tag_or_pos:
//!   position, flags }` (label flags: 1 mutable, 2 optional; constructor
//!   flags: 1 has a runtime tag, 2 has a result type). `TypeDecl::flags`:
//!   1 private, 2 immediate, 4 unboxed, 8 local constraint, 16 abbreviation.
//!   `TypeDetailsRow::representation` is a `record_representations` row for a
//!   record, a `layouts` row for a variant, NONE otherwise; `newtype_level`
//!   and `scope_level` are NONE when absent.
//! - Ranges of strings (`StrTuple`, block-type ancestors, external scopes)
//!   index `indices`, each a string. `PolyVar` and import attributes index
//!   `ranges`, a range of `string_pairs`.
//! - Missing longident component names become explicit unresolved rows with
//!   the raw diagnostic index: the printed section uses `#index`, while the
//!   structural section uses `<unresolved>`. A missing file name (for example
//!   `Location::none`'s) is NONE.
//!
//! Not kept, by design: abbreviation memos, `Tlink` levels (publication
//! follows links), the allocation identities of shapes and class blocks
//! (types/canonical_sig.rs leaves them out of a unit's interface), location
//! allocation identities, and the old row-field links (a frozen row has none).

use std::sync::RwLock;

use crate::fast_hash::AHashMap;
use crate::ident::Ident;
use crate::intern::StrIdx;
use crate::location::Position;
use crate::parser::longident::Longident;
use crate::tc::graph::{ARROW, CONSTR, GENERIC, Graph, LINK, NONE, Node, Param, TUPLE, Ty, VAR};
use crate::tc::segment::*;
use crate::tc::segment_writer::{Writer, head, push, tail};
use crate::types::asttypes::{MutableFlag, PrivateFlag};
use crate::types::decl::{
    AliasPresence, Attribute, AttributePayload, ConstructorArguments, ConstructorDeclaration,
    ExtStatus, ExtensionConstructor, LabelDeclaration, ModuleType, PrimKind, PrimitiveDescription,
    RecStatus as OldRecStatus, RecordRepresentation, Signature, SignatureItem, TypeDeclaration,
    TypeInlinedType, TypeKind, TypeRepresentation, ValueDescription, ValueKind,
};
use crate::types::decl_loc::{DeclLoc, DeclLocKind};
use crate::types::path::{Path, PathView};
use crate::types::shared_store::SharedGraph;
use crate::types::type_expr::{GENERIC_LEVEL, RowField, TypeDesc, TypeExprRef};
use crate::types::variant_runtime::LayoutRef;

const _: () = assert!(GENERIC_LEVEL as u32 == GENERIC);

/// One old published unit: its frozen graph, the signature whose types are
/// nodes of that graph, and what the graph does not hold.
pub struct Input<'a> {
    graph: &'a SharedGraph,
    signature: &'a Signature,
    unit: &'a str,
    deprecated: Option<&'a str>,
    /// The pool's name table, for longident components and file names.
    names: &'a RwLock<AHashMap<u32, String>>,
    /// Supplied by the signature's producer; never computed by a graph walk.
    digest: [u8; 32],
}

/// O(1): borrow a frozen unit; its producer supplies the digest.
impl<'a> Input<'a> {
    pub(crate) fn new(
        graph: &'a SharedGraph,
        signature: &'a Signature,
        unit: &'a str,
        deprecated: Option<&'a str>,
        names: &'a RwLock<AHashMap<u32, String>>,
        digest: [u8; 32],
    ) -> Self {
        Self {
            graph,
            signature,
            unit,
            deprecated,
            names,
            digest,
        }
    }
}

/// O(unit-name + deprecation bytes), with no graph walk. A versioned
/// compatibility digest carries the old producer's existing 64-bit signature
/// fingerprint and separate name/deprecation hashes; it is not cryptographic.
fn published_digest(unit: &crate::cmi::portable_types::PortablePersStruct) -> [u8; 32] {
    use std::hash::BuildHasher;
    let name = crate::fast_hash::FastState.hash_one(&unit.ps_name);
    let deprecation = crate::fast_hash::FastState.hash_one(&unit.ps_deprecated);
    let mut digest = [0; 32];
    digest[..8].copy_from_slice(&unit.fingerprint.to_le_bytes());
    digest[8..16].copy_from_slice(&name.to_le_bytes());
    digest[16..24].copy_from_slice(&deprecation.to_le_bytes());
    digest[24..].copy_from_slice(b"OLD-SIG1");
    digest
}

/// Expected O(1) unit-table lookup plus one OnceLock read on a warm success;
/// cloning a cached error additionally copies its message bytes. The first
/// request costs stored-graph materialization (if needed) plus [`from_old`],
/// and hashes the unit name/deprecation bytes. It allocates one cached Arc;
/// ordinary old-checker registration and loading never request conversion.
pub fn published_segment(
    unit: &std::sync::Arc<crate::cmi::portable_types::PortablePersStruct>,
    ctx: &crate::types::context::TypeContext,
) -> Result<std::sync::Arc<Segment>, String> {
    ctx.world().converted_segment(unit, || {
        unit.with_published_graph(ctx, |published| {
            from_old(Input::new(
                &published.graph,
                &published.signature,
                &unit.ps_name,
                unit.ps_deprecated.as_deref(),
                &published.names,
                published_digest(unit),
            ))
        })
    })
}

/// `segment`, which the new checker published of `unit`, is what [`published_segment`]
/// gives from now on, without a conversion. It gets the digest a converted one has.
/// O(unit name): one unit-table probe.
pub(crate) fn hold_segment(
    unit: &std::sync::Arc<crate::cmi::portable_types::PortablePersStruct>,
    mut segment: std::sync::Arc<Segment>,
    ctx: &crate::types::context::TypeContext,
) {
    let own = std::sync::Arc::get_mut(&mut segment).expect("only the unit's compile has it");
    own.digest = published_digest(unit);
    ctx.world().hold_segment(unit, segment);
}

/// O(conversion + both canonical printers). Check mode explicitly requests
/// this unit's new representation, even when it has no dependent. The normal
/// old-checker path never calls this function. `checked` is what the new
/// checker published of the same source, when it judged the unit: its
/// `exact_signature` is that of the segment made of today's.
pub(crate) fn check_published(
    unit: &std::sync::Arc<crate::cmi::portable_types::PortablePersStruct>,
    checked: Option<&Segment>,
    values: Option<&str>,
) -> Result<(), String> {
    // Reference printing must not fill caches or overlays in the compiling
    // worker's context. This reader borrows the same immutable world.
    let ctx = crate::types::context::TypeContext::new(std::sync::Arc::new(
        crate::context::IdGenerator::new(),
    ));
    let old = crate::cmi::portable_types::internalize_pers_struct(unit.clone(), &ctx);
    let expected = crate::types::canonical_sig::canonical_signature(
        &ctx,
        &unit.ps_name,
        &old.ps_sig,
        unit.ps_deprecated.as_deref(),
        None,
    );
    let segment = published_segment(unit, &ctx)?;
    let actual = crate::tc::canonical::canonical_signature(&segment);
    compare_text(&unit.ps_name, "segment", &expected, &actual)?;
    let rebuilt = ctx.world().converted_old(unit, || super::to_old::to_old(&segment));
    let restored = rebuilt.canonical_text()?;
    compare_text(&unit.ps_name, "round-trip", &expected, &restored)?;
    if let Some(checked) = checked {
        let today = crate::tc::canonical::exact_signature(&segment);
        let new = crate::tc::canonical::exact_signature(checked);
        compare_text(&unit.ps_name, "new checker", &today, &new)?;
        log::debug!(target: "rescript_checker", "tc-published {}", unit.ps_name);
    } else if let Some(values) = values {
        // Of a unit whose modules cannot be published yet; see `tc::nested_values` for
        // what removes it. Its types, attributes and places are not compared.
        let today = crate::tc::nested_values::values_of_segment(&segment);
        compare_text(&unit.ps_name, "values of the new checker", &today, values)?;
        log::debug!(target: "rescript_checker", "tc-values-compared {}", unit.ps_name);
    }
    log::debug!(target: "rescript_checker", "tc-segment-canonical {}", unit.ps_name);
    Ok(())
}

/// O(the matching prefix in bytes); reports the unit and first differing line.
fn compare_text(
    unit: &str,
    representation: &str,
    expected: &str,
    actual: &str,
) -> Result<(), String> {
    let mut before = expected.split_inclusive('\n');
    let mut after = actual.split_inclusive('\n');
    let mut line = 1;
    loop {
        let a = before.next();
        let b = after.next();
        if a != b {
            return Err(format!(
                "checker signature mismatch in {unit} ({representation}), line {line}:\nold: {:?}\nnew: {:?}",
                a.unwrap_or("<end>"),
                b.unwrap_or("<end>"),
            ));
        }
        if a.is_none() {
            return Ok(());
        }
        line += 1;
    }
}

/// O(old nodes + edges + signature metadata + exports·log exports + fields·log fields), plus
/// `publish`'s cost. Reads each old node once in one linear pass; the
/// signature is walked once with an explicit stack; the name table's lock is
/// taken once. Panics on a handle that is not of the unit's graph, a level
/// below zero, or a row-field link, none of which a frozen graph holds.
/// A 10,000-node singleton-tuple chain takes exactly 10,000 old-source visits;
/// with publication the test counter is 40,001 (10,000 old visits,
/// 10,000 captures, 9,999 slots, 10,000 publication identities and two item steps). Metadata work is described
/// separately by the helpers below; it is not another old-node visit.
pub fn from_old(input: Input<'_>) -> Segment {
    run(input).0
}

/// Test builds count the old nodes read; the count is not a step.
struct OldVisits {
    #[cfg(test)]
    count: u64,
}

/// O(old nodes + edges + metadata + exports log exports + fields log fields
/// plus binder/reference sorting and captured nodes/slots). Each old node is read
/// once; publication additionally visits captured nodes and identity entries.
/// Dense buffers/pools use O(source + output) space; no per-node heap or hash
/// lookup. Returns the test-only old-source visit count alongside the segment.
///
/// A unit in which one stamp has two binders is converted a second time, each
/// node once for each scope that reads it: see [`Enclosing`].
fn run(input: Input<'_>) -> (Segment, OldVisits) {
    // The name table's lock is held for the conversion only, not publication.
    let (tc, writer, unit, visits) = {
        let names = input.names.read().unwrap();
        let mut convert = Convert::new(input.graph, &names);
        convert.nodes();
        let mut unit = convert.unit(input.unit, input.deprecated);
        convert.signatures(input.signature);
        let repeated = convert.resolve_scopes();
        if !repeated.is_empty() {
            convert = Convert::new(input.graph, &names);
            convert.enclosing = Some(Enclosing::new(repeated));
            unit = convert.unit(input.unit, input.deprecated);
            convert.signatures(input.signature);
            convert.resolve_scopes();
        }
        convert.resolve_mutabilities();
        let visits = OldVisits {
            #[cfg(test)]
            count: convert.old_visits,
        };
        (convert.tc, convert.w, unit, visits)
    };
    let segment = writer.finish(tc, unit, input.digest);
    (segment, visits)
}

/// O(1): the graph node of an old node of `graph`.
fn offset(graph: &SharedGraph, r: TypeExprRef) -> Ty {
    let offset = graph
        .node_offset(r)
        .expect("a published unit refers only to nodes of its own graph");
    Ty(offset as u32)
}

/// An identifier that binds a name in the signature, for scope resolution.
#[derive(Clone, Copy)]
struct Binder {
    stamp: i32,
    scope: u32,
}

/// Signature walk work: a signature to write into a `signatures` slot, or a
/// module type into a `module_types` slot. Thin references keep it 16 bytes.
#[derive(Clone, Copy)]
enum Task<'g> {
    Signature(&'g Signature, u32),
    ModuleType(&'g ModuleType, u32),
    /// The end of a scope: the length of `Enclosing::hidden` before it, and the
    /// scope around it.
    Leave(u32, u32),
}

/// The binders around the item being converted, in a unit where one stamp has
/// several: `module type of` copies a signature with its identifiers
/// (compiler/ml/typemod.ml:1739-1764), so `M` can be bound in the module type and in
/// what it was taken from. An identifier then belongs to the binder of the
/// nearest signature or functor around it, which is what OCaml's
/// `prefix_idents` gives it (compiler/ml/env.ml:1506-1555).
///
/// The copy can also share type nodes with the original, and one node then
/// names two binders. A segment's identifiers are resolved, so such a node is
/// converted once for each scope that reads it.
struct Enclosing {
    /// The stamps with several binders, sorted; the other fields that are
    /// indexed by stamp have one entry for each of these.
    stamps: Vec<i32>,
    /// The nearest binder's scope, NONE outside all of them.
    nearest: Vec<u32>,
    /// What the scopes that are open now replaced in `nearest`.
    hidden: Vec<(u32, u32)>,
    /// The innermost open scope that binds one of the stamps, 0 outside.
    scope: u32,
    scopes: u32,
    /// The segment's node for an old node (by offset) read in a scope.
    positions: AHashMap<(u32, u32), u32>,
    /// The old nodes in the order of the segment's nodes. Those past the
    /// graph's length are not converted yet; the current scope reads them.
    queue: Vec<u32>,
}

impl Enclosing {
    /// O(stamps), which are sorted.
    fn new(stamps: Vec<i32>) -> Self {
        Self {
            nearest: vec![NONE; stamps.len()],
            stamps,
            hidden: Vec::new(),
            scope: 0,
            scopes: 0,
            positions: AHashMap::default(),
            queue: Vec::new(),
        }
    }

    /// O(log stamps): the nearest binder of a stamp with several, NONE outside
    /// all of them; `None` for any other stamp.
    fn binder(&self, stamp: i32) -> Option<u32> {
        let at = self.stamps.binary_search(&stamp).ok()?;
        Some(self.nearest[at])
    }

    /// O(binders · log stamps): the task that ends the scope of `binders`, if
    /// one of them has a stamp with several. Of two binders of a stamp in one
    /// signature the later one is found, as by a lookup.
    fn enter<'g>(&mut self, binders: impl Iterator<Item = (i32, u32)>) -> Option<Task<'g>> {
        let leave = Task::Leave(self.hidden.len() as u32, self.scope);
        for (stamp, binder) in binders {
            if let Ok(at) = self.stamps.binary_search(&stamp) {
                self.hidden.push((at as u32, self.nearest[at]));
                self.nearest[at] = binder;
            }
        }
        let Task::Leave(before, _) = leave else {
            unreachable!("made above")
        };
        if self.hidden.len() as u32 == before {
            return None;
        }
        self.scopes += 1;
        self.scope = self.scopes;
        Some(leave)
    }

    /// O(binders of the scope that ends).
    fn leave(&mut self, hidden: u32, scope: u32) {
        while self.hidden.len() as u32 > hidden {
            let (at, binder) = self.hidden.pop().expect("a hidden binder");
            self.nearest[at as usize] = binder;
        }
        self.scope = scope;
    }

    /// Expected O(1): the segment's node for the old node at `offset`, read in
    /// the current scope.
    fn node(&mut self, offset: u32) -> u32 {
        *self
            .positions
            .entry((offset, self.scope))
            .or_insert_with(|| {
                self.queue.push(offset);
                self.queue.len() as u32 - 1
            })
    }
}

/// O(1): the stamp of the identifier an item binds; 0, which binds nothing,
/// for a class.
fn bound_stamp(item: &SignatureItem) -> i32 {
    match item {
        SignatureItem::SigValue(id, ..)
        | SignatureItem::SigType(id, ..)
        | SignatureItem::SigTypext(id, ..)
        | SignatureItem::SigModule(id, ..)
        | SignatureItem::SigModtype(id, ..) => id.stamp(),
        SignatureItem::SigClass | SignatureItem::SigClassType => 0,
    }
}

/// Longident walk work, an explicit post-order.
#[derive(Clone, Copy)]
enum LidStep<'g> {
    Enter(&'g Longident),
    Exit(&'g Longident),
}

struct Convert<'g> {
    graph: &'g SharedGraph,
    names: &'g AHashMap<u32, String>,
    /// A detached graph's portable file keys and names, sorted by key.
    files: Vec<(u32, &'g str)>,
    tc: Graph,
    w: Writer,
    /// Path rows by interned path node, which has no dense index, and by the
    /// scope that reads it (`Enclosing::scope`, 0 without one).
    path_rows: AHashMap<(usize, u32), u32>,
    path_work: Vec<Path>,
    lid_work: Vec<LidStep<'g>>,
    lid_results: Vec<u32>,
    /// Layout row by layout offset, NONE before its first reference.
    layout_rows: Vec<u32>,
    /// (old persistent cell identity, extra-descriptor row), once per field.
    mutability_work: Vec<(u32, u32)>,
    /// The binders of stamps that `enclosing` does not hold.
    binders: Vec<Binder>,
    /// Set when one stamp has several binders in the unit.
    enclosing: Option<Enclosing>,
    unit_name: u32,
    #[cfg(test)]
    old_visits: u64,
}

impl<'g> Convert<'g> {
    /// O(layouts + file names · log file names), no node is read.
    fn new(graph: &'g SharedGraph, names: &'g AHashMap<u32, String>) -> Self {
        let mut files: Vec<(u32, &'g str)> = if graph.is_detached() {
            graph
                .carried
                .file_names
                .iter()
                .map(|(key, name)| (*key, name.as_str()))
                .collect()
        } else {
            Vec::new()
        };
        files.sort_unstable_by_key(|(key, _)| *key);
        let sizes = graph.sizes();
        let tc = Graph {
            nodes: Vec::with_capacity(sizes.nodes),
            lists: Vec::with_capacity(sizes.list_items + sizes.nodes),
            params: Vec::with_capacity(sizes.arg_items),
            ..Graph::default()
        };
        Self {
            graph,
            names,
            files,
            tc,
            w: Writer::default(),
            path_rows: AHashMap::default(),
            path_work: Vec::new(),
            lid_work: Vec::new(),
            lid_results: Vec::new(),
            layout_rows: vec![NONE; graph.layouts().len()],
            mutability_work: Vec::new(),
            binders: Vec::new(),
            enclosing: None,
            unit_name: NONE,
            #[cfg(test)]
            old_visits: 0,
        }
    }

    /// Amortized O(1): a name the pool's table holds, as a string.
    fn component(&mut self, name: StrIdx) -> Option<u32> {
        let names = self.names;
        let text = names.get(&name.raw())?;
        Some(self.w.string(text.as_str()))
    }

    /// One step per old node, O(nodes + edges + path and row metadata). A
    /// linear pass in offset order: a child is named by its offset whether
    /// or not it has been read, so there is no forwarding table, no queue
    /// and no recursion.
    fn nodes(&mut self) {
        for offset in 0..self.graph.nodes().len() {
            self.node(offset);
        }
    }

    /// The nodes the current scope reads and that have no row yet, with what
    /// they reach: one step for each old node and scope that reads it. Nothing
    /// to do when [`Self::nodes`] converted the graph.
    fn nodes_of_scope(&mut self) {
        while let Some(enclosing) = &self.enclosing
            && let Some(&offset) = enclosing.queue.get(self.tc.nodes.len())
        {
            self.node(offset as usize);
        }
    }

    /// Amortized O(1): the segment's node for an old node.
    fn ty(&mut self, r: TypeExprRef) -> Ty {
        let ty = offset(self.graph, r);
        match &mut self.enclosing {
            None => ty,
            Some(enclosing) => Ty(enclosing.node(ty.0)),
        }
    }

    /// O(edges + path and row metadata): the next node of the segment, made of
    /// the old node at `offset`.
    fn node(&mut self, offset: usize) {
        let graph = self.graph;
        let node = &graph.nodes()[offset];
        #[cfg(test)]
        {
            crate::tc::steps::tick();
            self.old_visits += 1;
        }
        let level = u32::try_from(node.level).expect("a published level is not negative");
        let b = self.tc.lists.len() as u32;
        let converted = match node.desc {
            TypeDesc::Tvar(name) => Node {
                head: VAR,
                level,
                a: self.w.opt_string(name.map(|name| name.as_str())),
                b: 0,
            },
            TypeDesc::Tlink(target) => Node {
                head: LINK,
                level,
                a: self.ty(target).0,
                b: 0,
            },
            TypeDesc::Tarrow { args, ret } => {
                let start = self.tc.params.len() as u32;
                let args = graph.args(args);
                for arg in args {
                    let label = arg.label();
                    let (name, loc) = match label.label_name() {
                        None => (NONE, NONE),
                        Some(name) => {
                            let name = self.w.string(name);
                            assert!(name < 1 << 31, "label string limit");
                            (
                                name << 1 | u32::from(label.is_optional()),
                                self.loc(label.loc()),
                            )
                        }
                    };
                    let ty = self.ty(arg.typ);
                    self.tc.params.push(Param {
                        ty,
                        label: name,
                        loc,
                    });
                }
                Node {
                    head: head(ARROW, args.len()),
                    level,
                    a: self.ty(ret).0,
                    b: start,
                }
            }
            TypeDesc::Ttuple(elements) => {
                let elements = graph.list(elements);
                self.slots(elements);
                Node {
                    head: head(TUPLE, elements.len()),
                    level,
                    a: 0,
                    b,
                }
            }
            TypeDesc::Tconstr { path, args, .. } => {
                let path = self.path(path);
                let args = graph.list(args);
                self.tc.lists.push(Ty(NONE));
                self.slots(args);
                Node {
                    head: head(CONSTR, args.len()),
                    level,
                    a: path,
                    b,
                }
            }
            TypeDesc::Tobject { fields } => {
                self.slot(fields);
                self.extended(level, ExtraDescriptor::Object, b)
            }
            TypeDesc::Tfield {
                name,
                mutability,
                typ,
                rest,
            } => {
                assert!(
                    mutability.is_persistent(),
                    "a published field cell is persistent"
                );
                let extra = ExtraDescriptor::Field {
                    name: self.w.string(name.as_str()),
                    mutability: NONE,
                };
                self.slot(typ);
                self.slot(rest);
                let node = self.extended(level, extra, b);
                self.mutability_work.push((mutability.0, node.a));
                node
            }
            TypeDesc::Tnil => self.extended(level, ExtraDescriptor::Nil, b),
            TypeDesc::Tsubst(target) => {
                self.slot(target);
                self.extended(level, ExtraDescriptor::Substitution, b)
            }
            TypeDesc::Tunivar(name) => {
                let name = self.w.opt_string(name.map(|name| name.as_str()));
                self.extended(level, ExtraDescriptor::Univar(name), b)
            }
            TypeDesc::Tpoly { body, vars } => {
                self.slot(body);
                self.slots(graph.list(vars));
                self.extended(level, ExtraDescriptor::Poly, b)
            }
            TypeDesc::Tvariant(row) => {
                let row = self.variant(graph.row(row), b);
                self.extended(level, ExtraDescriptor::Variant(row), b)
            }
            TypeDesc::Tpackage { path, lids, args } => {
                let path = self.path(path);
                let start = self.w.rows.indices.len() as u32;
                for lid in graph.lids(lids) {
                    let row = self.longident(lid);
                    self.w.rows.indices.push(row);
                }
                let longidents = tail(self.w.rows.indices.len(), start);
                let args = graph.list(args);
                self.slots(args);
                let row = PackageRow {
                    path,
                    longidents,
                    arguments: Range {
                        start: 0,
                        len: args.len() as u32,
                    },
                };
                let row = push(&mut self.w.rows.packages, row);
                self.extended(level, ExtraDescriptor::Package(row), b)
            }
        };
        self.tc.push(converted);
    }

    /// O(fields · log fields): sort cell identities collected during the only
    /// source-node pass. Cells have process-wide sparse IDs, not graph offsets;
    /// an identity sort avoids both a hash probe per node and a world-sized
    /// forwarding array. Only the compact field rows are revisited, not the
    /// source graph. Equal values never merge different cells.
    fn resolve_mutabilities(&mut self) {
        let mut work = std::mem::take(&mut self.mutability_work);
        work.sort_unstable_by_key(|&(cell, _)| cell);
        let mut previous = None;
        let mut index = NONE;
        for (raw, extra) in work {
            if previous != Some(raw) {
                let cell = crate::types::type_expr::MutabilityRef(raw);
                index = push(
                    &mut self.w.rows.mutabilities,
                    cell.persistent_value() == MutableFlag::Mutable,
                );
                previous = Some(raw);
            }
            let ExtraDescriptor::Field { mutability, .. } =
                &mut self.w.rows.descriptor_extras[extra as usize]
            else {
                unreachable!("only field descriptors carry cells")
            };
            *mutability = index;
        }
    }

    /// Amortized O(1): append one list slot.
    fn slot(&mut self, r: TypeExprRef) {
        let ty = self.ty(r);
        self.tc.lists.push(ty);
    }

    /// Amortized O(children): append list slots.
    fn slots(&mut self, children: &[TypeExprRef]) {
        for &child in children {
            self.slot(child);
        }
    }

    /// Amortized O(1): an extended descriptor whose slots start at `b`.
    fn extended(&mut self, level: u32, extra: ExtraDescriptor, b: u32) -> Node {
        let a = push(&mut self.w.rows.descriptor_extras, extra);
        Node {
            head: head(TUPLE, self.tc.lists.len() - b as usize) | EXTENDED,
            level,
            a,
            b,
        }
    }

    /// O(fields + their types + name arguments): a row's slots and rows.
    fn variant(&mut self, row: &'g crate::types::type_expr::RowDesc, b: u32) -> u32 {
        let fields = self.w.rows.row_fields.len() as u32;
        for (label, field) in row.row_fields.iter() {
            let first = self.tc.lists.len() as u32 - b;
            let kind = match field {
                RowField::Rpresent(ty) => {
                    if let Some(ty) = ty {
                        self.slot(*ty);
                    }
                    RowFieldKind::Present
                }
                RowField::Reither {
                    constant,
                    types,
                    matched,
                    link,
                } => {
                    assert!(link.is_null(), "a published row field has no link");
                    self.slots(types);
                    RowFieldKind::Either {
                        constant: *constant,
                        matched: *matched,
                    }
                }
                RowField::Rabsent => RowFieldKind::Absent,
            };
            let types = tail(self.tc.lists.len() - b as usize, first);
            let row = RowFieldRow {
                name: self.w.string(label.as_str()),
                types,
                link: NONE,
                kind,
            };
            self.w.rows.row_fields.push(row);
        }
        let fields = tail(self.w.rows.row_fields.len(), fields);
        let more = self.tc.lists.len() as u32 - b;
        self.slot(row.row_more);
        let (name, name_arguments) = match &row.row_name {
            Some((path, args)) => {
                let path = self.path(*path);
                let first = self.tc.lists.len() as u32 - b;
                self.slots(args);
                (path, tail(self.tc.lists.len() - b as usize, first))
            }
            None => (NONE, Range::default()),
        };
        let row = VariantRow {
            fields,
            more,
            name,
            name_arguments,
            closed: row.row_closed,
            fixed: row.row_fixed,
        };
        push(&mut self.w.rows.variants, row)
    }

    /// O(components), explicit post-order, reused buffers.
    fn longident(&mut self, root: &'g Longident) -> u32 {
        self.lid_work.clear();
        self.lid_results.clear();
        self.lid_work.push(LidStep::Enter(root));
        while let Some(step) = self.lid_work.pop() {
            let row = match step {
                LidStep::Enter(lid) => match lid {
                    Longident::Lident(name) => match self.component(*name) {
                        Some(name) => LongidentRow::Ident(name),
                        None => LongidentRow::Unresolved(name.raw()),
                    },
                    Longident::Ldot(prefix, _) => {
                        self.lid_work.push(LidStep::Exit(lid));
                        self.lid_work.push(LidStep::Enter(prefix));
                        continue;
                    }
                    Longident::Lapply(functor, argument) => {
                        self.lid_work.push(LidStep::Exit(lid));
                        self.lid_work.push(LidStep::Enter(argument));
                        self.lid_work.push(LidStep::Enter(functor));
                        continue;
                    }
                },
                LidStep::Exit(lid) => match lid {
                    Longident::Ldot(_, name) => {
                        let parent = self.lid_results.pop().expect("a prefix row");
                        match self.component(*name) {
                            Some(name) => LongidentRow::Dot { parent, name },
                            None => LongidentRow::UnresolvedDot { parent, raw: name.raw() },
                        }
                    }
                    Longident::Lapply(..) => {
                        let argument = self.lid_results.pop().expect("an argument row");
                        let functor = self.lid_results.pop().expect("a functor row");
                        LongidentRow::Apply { functor, argument }
                    }
                    Longident::Lident(_) => unreachable!("an identifier is never exited"),
                },
            };
            let row = push(&mut self.w.rows.longidents, row);
            self.lid_results.push(row);
        }
        self.lid_results.pop().expect("a longident row")
    }

    /// Amortized O(1) for a converted path; otherwise O(new path nodes) with
    /// an explicit stack. Rows are shared by interned path node.
    fn path(&mut self, path: Path) -> u32 {
        let scope = self
            .enclosing
            .as_ref()
            .map_or(0, |enclosing| enclosing.scope);
        if let Some(&row) = self.path_rows.get(&(path.node_addr(), scope)) {
            return row;
        }
        self.path_work.clear();
        self.path_work.push(path);
        while let Some(top) = self.path_work.last().copied() {
            if self.path_rows.contains_key(&(top.node_addr(), scope)) {
                self.path_work.pop();
                continue;
            }
            let row = match *top.view() {
                PathView::Pident(id) => Some(PathRow::Ident(self.ident(id, NONE))),
                PathView::Pdot(parent, name, position) => {
                    match self.path_rows.get(&(parent.node_addr(), scope)).copied() {
                        Some(parent) => Some(PathRow::Dot {
                            parent,
                            name: self.w.string(name.as_str()),
                            position,
                        }),
                        None => {
                            self.path_work.push(parent);
                            None
                        }
                    }
                }
                PathView::Papply(functor, argument) => {
                    let f = self.path_rows.get(&(functor.node_addr(), scope)).copied();
                    let a = self.path_rows.get(&(argument.node_addr(), scope)).copied();
                    match (f, a) {
                        (Some(functor), Some(argument)) => {
                            Some(PathRow::Apply { functor, argument })
                        }
                        _ => {
                            if f.is_none() {
                                self.path_work.push(functor);
                            }
                            if a.is_none() {
                                self.path_work.push(argument);
                            }
                            None
                        }
                    }
                }
            };
            if let Some(row) = row {
                self.path_work.pop();
                let index = push(&mut self.w.rows.paths, row);
                self.path_rows.insert((top.node_addr(), scope), index);
            }
        }
        self.path_rows[&(path.node_addr(), scope)]
    }

    /// Amortized O(path) or O(1). An absent source path becomes an absolute
    /// binder address: (this unit, ordered item), not a name to resolve in an
    /// importing environment. This is the publication qualification of
    /// compiler/ml/env.ml:1369-1402 (prefix_idents), using a binder address.
    fn declared_path(&mut self, path: Option<Path>, ident: u32) -> u32 {
        match path {
            Some(path) => self.path(path),
            None => push(&mut self.w.rows.paths, PathRow::Ident(ident)),
        }
    }

    /// Amortized O(1): an identifier row. `scope` is NONE for an identifier
    /// that binds nothing: [`Self::resolve_scopes`] finds its binder, unless its
    /// stamp has several.
    fn ident(&mut self, id: Ident, mut scope: u32) -> u32 {
        if scope == NONE
            && let Some(enclosing) = &self.enclosing
        {
            scope = enclosing.binder(id.stamp()).unwrap_or(NONE);
        }
        let row = IdentRow {
            name: self.w.string(id.name()),
            stamp: id.stamp(),
            flags: u32::from(id.flags().bits()),
            scope,
        };
        push(&mut self.w.rows.identifiers, row)
    }

    /// Amortized O(1): the identifier of a binder whose scope is `scope`.
    fn binder(&mut self, id: Ident, scope: u32) -> u32 {
        let row = self.ident(id, scope);
        let stamp = id.stamp();
        if (self.enclosing.as_ref()).is_none_or(|enclosing| enclosing.binder(stamp).is_none()) {
            self.binders.push(Binder { stamp, scope });
        }
        row
    }

    /// O(binders · log binders + identifiers · log binders), no walk: give
    /// every identifier naming a binder of the signature that binder's
    /// scope (compiler/ext/ident.ml:75: equal nonzero stamps), and the unit's own
    /// persistent identifier `UNIT_SCOPE`. Returns the stamps with several
    /// binders, sorted: what this gives their identifiers is not to be used.
    fn resolve_scopes(&mut self) -> Vec<i32> {
        let mut binders = std::mem::take(&mut self.binders);
        binders.sort_unstable_by_key(|binder| binder.stamp);
        let unit = self.unit_name;
        for row in self.w.rows.identifiers.iter_mut() {
            if row.scope != NONE {
                continue;
            }
            if row.stamp == 0 {
                if row.name == unit {
                    row.scope = UNIT_SCOPE;
                }
                continue;
            }
            let at = binders.partition_point(|binder| binder.stamp < row.stamp);
            if let Some(binder) = binders.get(at)
                && binder.stamp == row.stamp
            {
                row.scope = binder.scope;
            }
        }
        let mut repeated: Vec<i32> = (binders.windows(2))
            .filter(|pair| pair[0].stamp == pair[1].stamp && pair[0].stamp != 0)
            .map(|pair| pair[0].stamp)
            .collect();
        repeated.dedup();
        repeated
    }

    /// O(1) plus file-name lookups: a location row.
    fn loc(&mut self, loc: DeclLoc) -> u32 {
        let graph = self.graph;
        let location = match loc.kind() {
            DeclLocKind::Source => loc.source_location().expect("a source handle"),
            DeclLocKind::Shared => {
                assert_eq!(loc.owner(), graph.base(), "a location of another graph");
                graph.locations().get(loc.index())
            }
            DeclLocKind::Portable => {
                assert!(graph.is_detached(), "a portable location in a pool graph");
                graph.locations().get(loc.index())
            }
            kind @ (DeclLocKind::Local | DeclLocKind::Store) => {
                panic!("{kind:?} location in a published unit")
            }
        };
        let row = LocationRow {
            start: self.position(location.loc_start),
            end: self.position(location.loc_end),
            origin: location.origin.raw(),
            ghost: location.loc_ghost,
        };
        push(&mut self.w.rows.locations, row)
    }

    /// O(log file names) for a detached graph, else one name-table probe.
    fn position(&mut self, position: Position) -> PositionRow {
        let raw = position.file_name.raw();
        let names = self.names;
        let name = if self.graph.is_detached() {
            self.files
                .binary_search_by_key(&raw, |(key, _)| *key)
                .ok()
                .map(|index| self.files[index].1)
        } else {
            names.get(&raw).map(String::as_str)
        };
        PositionRow {
            filename: self.w.opt_string(name),
            line: position.line,
            beginning_of_line: position.bol,
            offset: position.cnum,
        }
    }

    /// O(1): the unit's row; its signature is `signatures[0]`.
    fn unit(&mut self, unit: &'g str, deprecated: Option<&'g str>) -> UnitRow {
        let name = self.w.string(unit);
        self.unit_name = name;
        let path = self.path(Path::pident(Ident::create_persistent(unit)));
        UnitRow {
            name,
            deprecated: self.w.opt_string(deprecated),
            signature: 0,
            path,
        }
    }

    /// O(items + declaration metadata), one explicit stack of 16-byte tasks
    /// whatever the nesting of modules and functors.
    fn signatures(&mut self, top: &'g Signature) {
        let mut work = Vec::new();
        let slot = push(&mut self.w.rows.signatures, Range::default());
        work.push(Task::Signature(top, slot));
        while let Some(task) = work.pop() {
            match task {
                Task::Signature(signature, slot) => {
                    let start = self.w.rows.ordered_items.len() as u32;
                    if let Some(enclosing) = &mut self.enclosing {
                        let binders = signature.iter().map(bound_stamp).zip(start..);
                        work.extend(enclosing.enter(binders));
                    }
                    for item in signature.iter() {
                        let row = self.item(item, slot, &mut work);
                        push(&mut self.w.rows.ordered_items, row);
                    }
                    self.nodes_of_scope();
                    self.w.rows.signatures[slot as usize] =
                        tail(self.w.rows.ordered_items.len(), start);
                }
                Task::ModuleType(module_type, slot) => {
                    let row = self.module_type(module_type, slot, &mut work);
                    self.w.rows.module_types[slot as usize] = row;
                }
                Task::Leave(hidden, scope) => {
                    let enclosing = self.enclosing.as_mut().expect("a scope was entered");
                    enclosing.leave(hidden, scope);
                }
            }
        }
    }

    /// O(the item's declaration metadata); a nested module type is deferred.
    /// `table` is the enclosing signature's slot, which names its exports.
    fn item(
        &mut self,
        item: &'g SignatureItem,
        table: u32,
        work: &mut Vec<Task<'g>>,
    ) -> SignatureItemRow {
        let index = self.w.rows.ordered_items.len() as u32;
        let first = self.w.root_count();
        let row = match item {
            SignatureItem::SigValue(id, decl) => {
                let ident = self.binder(*id, index);
                let declaration = self.value(decl, ident);
                self.w.export(table, id.name(), ExportKind::Value, declaration, index);
                SignatureItemRow {
                    ident,
                    declaration,
                    kind: SignatureKind::Value,
                    status: ItemStatus::Ordinary,
                }
            }
            SignatureItem::SigType(id, decl, rec) => {
                let ident = self.binder(*id, index);
                let declaration = self.type_declaration(decl, table, index, ident);
                self.w.export(table, id.name(), ExportKind::Type, declaration, index);
                SignatureItemRow {
                    ident,
                    declaration,
                    kind: SignatureKind::Type,
                    status: ItemStatus::Recursive(rec_status(*rec)),
                }
            }
            SignatureItem::SigTypext(id, ext, status) => {
                let ident = self.binder(*id, index);
                let declaration = self.extension(ext);
                let payload = declaration | EXTENSION_PAYLOAD;
                self.w.export(table, id.name(), ExportKind::Constructor, payload, index);
                SignatureItemRow {
                    ident,
                    declaration,
                    kind: SignatureKind::Extension,
                    status: ItemStatus::Extension(match status {
                        ExtStatus::TextFirst => ExtensionStatus::First,
                        ExtStatus::TextNext => ExtensionStatus::Next,
                        ExtStatus::TextException => ExtensionStatus::Exception,
                    }),
                }
            }
            SignatureItem::SigModule(id, decl, rec) => {
                let ident = self.binder(*id, index);
                let module_type = self.defer(&decl.md_type, work);
                let attributes = self.attributes(&decl.md_attributes);
                let loc = self.loc(decl.md_loc);
                let path = self.declared_path(decl.md_path, ident);
                let row = ModuleRow {
                    module_type,
                    attributes,
                    loc,
                    path,
                };
                let declaration = push(&mut self.w.rows.modules, row);
                self.w.export(table, id.name(), ExportKind::Module, declaration, index);
                SignatureItemRow {
                    ident,
                    declaration,
                    kind: SignatureKind::Module,
                    status: ItemStatus::Recursive(rec_status(*rec)),
                }
            }
            SignatureItem::SigModtype(id, decl) => {
                let ident = self.binder(*id, index);
                let module_type = match &decl.mtd_type {
                    Some(module_type) => self.defer(module_type, work),
                    None => NONE,
                };
                let attributes = self.attributes(&decl.mtd_attributes);
                let loc = self.loc(decl.mtd_loc);
                let row = ModuleRow {
                    module_type,
                    attributes,
                    loc,
                    path: self.declared_path(None, ident),
                };
                let declaration = push(&mut self.w.rows.modules, row);
                self.w.export(table, id.name(), ExportKind::ModuleType, declaration, index);
                SignatureItemRow {
                    ident,
                    declaration,
                    kind: SignatureKind::ModuleType,
                    status: ItemStatus::Ordinary,
                }
            }
            SignatureItem::SigClass => SignatureItemRow {
                ident: NONE,
                declaration: NONE,
                kind: SignatureKind::Class,
                status: ItemStatus::Ordinary,
            },
            SignatureItem::SigClassType => SignatureItemRow {
                ident: NONE,
                declaration: NONE,
                kind: SignatureKind::ClassType,
                status: ItemStatus::Ordinary,
            },
        };
        self.w.close_scheme(first);
        row
    }

    /// Amortized O(1): reserve a module type's row and queue it.
    fn defer(&mut self, module_type: &'g ModuleType, work: &mut Vec<Task<'g>>) -> u32 {
        let slot = push(&mut self.w.rows.module_types, ModuleTypeRow::Ident(NONE));
        work.push(Task::ModuleType(module_type, slot));
        slot
    }

    /// O(1) plus its path; nested signatures and module types are queued.
    fn module_type(
        &mut self,
        module_type: &'g ModuleType,
        slot: u32,
        work: &mut Vec<Task<'g>>,
    ) -> ModuleTypeRow {
        match module_type {
            ModuleType::MtyIdent(path) => ModuleTypeRow::Ident(self.path(*path)),
            ModuleType::MtyAlias(presence, path) => ModuleTypeRow::Alias {
                path: self.path(**path),
                present: *presence == AliasPresence::MtaPresent,
            },
            ModuleType::MtySignature(signature) => {
                let signatures = push(&mut self.w.rows.signatures, Range::default());
                work.push(Task::Signature(signature, signatures));
                ModuleTypeRow::Signature(signatures)
            }
            ModuleType::MtyFunctor {
                param,
                param_type,
                result,
            } => {
                let parameter = self.binder(*param, FUNCTOR_SCOPE | slot);
                let parameter_type = match param_type {
                    Some(module_type) => self.defer(module_type, work),
                    None => NONE,
                };
                // The parameter is bound in the result only.
                if let Some(enclosing) = &mut self.enclosing {
                    let binder = (param.stamp(), FUNCTOR_SCOPE | slot);
                    work.extend(enclosing.enter(std::iter::once(binder)));
                }
                let result = self.defer(result, work);
                ModuleTypeRow::Functor {
                    parameter,
                    parameter_type,
                    result,
                }
            }
        }
    }

    /// Amortized O(1): a root of the current item.
    fn root(&mut self, r: TypeExprRef) -> u32 {
        let ty = self.ty(r);
        self.w.root(ty)
    }

    /// Amortized O(1) or O(None).
    fn opt_root(&mut self, r: Option<TypeExprRef>) -> u32 {
        match r {
            Some(r) => self.root(r),
            None => NONE,
        }
    }

    /// Amortized O(types): consecutive roots.
    fn root_list(&mut self, types: &[TypeExprRef]) -> Range {
        let start = self.w.root_count();
        for &ty in types {
            self.root(ty);
        }
        tail(self.w.root_count() as usize, start)
    }

    /// O(its attributes and primitive).
    fn value(&mut self, decl: &'g ValueDescription, ident: u32) -> u32 {
        let ty = self.root(decl.val_type);
        let primitive = match &decl.val_kind {
            ValueKind::ValReg => NONE,
            ValueKind::ValPrim(primitive) => self.primitive(primitive),
        };
        let row = ValueRow {
            ty,
            primitive,
            attributes: self.attributes(&decl.val_attributes),
            loc: self.loc(decl.val_loc),
            path: self.declared_path(decl.val_path, ident),
        };
        push(&mut self.w.rows.values, row)
    }

    /// O(the declaration's metadata): the hot and cold rows of a type and
    /// the export entries of its constructors and labels.
    fn type_declaration(
        &mut self,
        decl: &'g TypeDeclaration,
        table: u32,
        order: u32,
        ident: u32,
    ) -> u32 {
        let parameter_roots = self.root_list(&decl.type_params);
        let manifest = self.opt_root(decl.type_manifest);
        let variance_start = self.w.rows.variance.len() as u32;
        self.w.rows
            .variance
            .extend(decl.type_variance.iter().map(|variance| variance.bits()));
        let variance = tail(self.w.rows.variance.len(), variance_start);
        let attributes = self.attributes(&decl.type_attributes);
        let loc = self.loc(decl.type_loc);
        let path = self.declared_path(decl.type_path, ident);
        let members = self.w.rows.members.len() as u32;
        let (kind, representation) = match &decl.type_kind {
            TypeKind::TypeAbstract => (DeclarationKind::Abstract, NONE),
            TypeKind::TypeOpen => (DeclarationKind::Open, NONE),
            TypeKind::TypeRecord(labels, representation) => {
                for (position, label) in labels.iter().enumerate() {
                    let args = self.label(label);
                    let flags = u32::from(label.ld_mutable == MutableFlag::Mutable)
                        | u32::from(label.ld_optional) << 1;
                    let member = MemberDecl {
                        name: self.w.string(label.ld_id.name()),
                        args,
                        tag_or_pos: position as u32,
                        flags,
                    };
                    let member = push(&mut self.w.rows.members, member);
                    self.w.export(table, label.ld_id.name(), ExportKind::Label, member, order);
                }
                (
                    DeclarationKind::Record,
                    self.record_representation(representation),
                )
            }
            TypeKind::TypeVariant(constructors, layout) => {
                for (position, constructor) in constructors.iter().enumerate() {
                    let args = self.constructor(constructor);
                    let flags = u32::from(constructor.cd_runtime_tag.is_some())
                        | u32::from(constructor.cd_res.is_some()) << 1;
                    let member = MemberDecl {
                        name: self.w.string(constructor.cd_id.name()),
                        args,
                        tag_or_pos: position as u32,
                        flags,
                    };
                    let member = push(&mut self.w.rows.members, member);
                    let name = constructor.cd_id.name();
                    self.w.export(table, name, ExportKind::Constructor, member, order);
                }
                (DeclarationKind::Variant, self.layout(*layout))
            }
        };
        let member_len = self.w.rows.members.len() as u32 - members;
        let inlined_start = self.w.rows.inlined_records.len() as u32;
        for inlined in &decl.type_inlined_types {
            let TypeInlinedType::Record { type_name, labels } = inlined;
            let row = InlinedRecordRow {
                name: self.w.string(type_name),
                labels: self.labels(labels),
            };
            self.w.rows.inlined_records.push(row);
        }
        let inlined_records = tail(self.w.rows.inlined_records.len(), inlined_start);
        let shape = self.w.shape(&decl.type_shape);
        let (newtype_level, scope_level) = match decl.type_newtype_level {
            Some((newtype, scope)) => (newtype as u32, scope as u32),
            None => (NONE, NONE),
        };
        let flags = u8::from(decl.type_private == PrivateFlag::Private)
            | u8::from(decl.type_immediate) << 1
            | u8::from(decl.type_representation == TypeRepresentation::Unboxed) << 2
            | u8::from(decl.type_newtype_level.is_some()) << 3
            | u8::from(decl.type_manifest.is_some()) << 4;
        let hot = TypeDecl {
            kind,
            flags,
            arity: u16::try_from(decl.type_arity).expect("type arity limit"),
            params: parameter_roots.start,
            manifest,
            members,
            member_len,
            path,
            loc,
            variance: variance_start,
        };
        let index = push(&mut self.w.rows.type_declarations, hot);
        let cold = TypeDetailsRow {
            parameter_roots,
            variance,
            attributes,
            inlined_records,
            representation,
            shape,
            newtype_level,
            scope_level,
        };
        assert_eq!(push(&mut self.w.rows.type_details, cold), index);
        index
    }

    /// O(labels and their attributes): one contiguous range of label rows.
    fn labels(&mut self, labels: &'g [LabelDeclaration]) -> Range {
        let start = self.w.rows.labels.len() as u32;
        for label in labels {
            self.label(label);
        }
        tail(self.w.rows.labels.len(), start)
    }

    /// O(the label's attributes), amortized O(1) otherwise. The ordinary
    /// record caller writes its member/export rows in this same source pass.
    fn label(&mut self, label: &'g LabelDeclaration) -> u32 {
        let row = LabelRow {
            ident: self.ident(label.ld_id, NONE),
            runtime_name: self.w.opt_string(label.ld_runtime_name.as_deref()),
            ty: self.root(label.ld_type),
            attributes: self.attributes(&label.ld_attributes),
            loc: self.loc(label.ld_loc),
            mutable: label.ld_mutable == MutableFlag::Mutable,
            optional: label.ld_optional,
        };
        push(&mut self.w.rows.labels, row)
    }

    /// O(the constructor's metadata).
    fn constructor(&mut self, constructor: &'g ConstructorDeclaration) -> u32 {
        let ident = self.ident(constructor.cd_id, NONE);
        let runtime_tag = match &constructor.cd_runtime_tag {
            Some(tag) => self.w.literal(tag),
            None => NONE,
        };
        let row = ConstructorRow {
            ident,
            runtime_tag,
            arguments: self.constructor_arguments(&constructor.cd_args),
            result: self.opt_root(constructor.cd_res),
            attributes: self.attributes(&constructor.cd_attributes),
            loc: self.loc(constructor.cd_loc),
        };
        push(&mut self.w.rows.constructors, row)
    }

    /// O(arguments).
    fn constructor_arguments(&mut self, arguments: &'g ConstructorArguments) -> u32 {
        let row = match arguments {
            ConstructorArguments::CstrTuple(types) => {
                ConstructorArgumentsRow::Tuple(self.root_list(types))
            }
            ConstructorArguments::CstrRecord(labels) => {
                ConstructorArgumentsRow::Record(self.labels(labels))
            }
        };
        push(&mut self.w.rows.constructor_arguments, row)
    }

    /// O(the extension's metadata).
    fn extension(&mut self, ext: &'g ExtensionConstructor) -> u32 {
        let path = self.path(ext.ext_type_path);
        let row = ExtensionRow {
            path,
            parameters: self.root_list(&ext.ext_type_params),
            arguments: self.constructor_arguments(&ext.ext_args),
            result: self.opt_root(ext.ext_ret_type),
            attributes: self.attributes(&ext.ext_attributes),
            loc: self.loc(ext.ext_loc),
            private: ext.ext_private == PrivateFlag::Private,
            exception: ext.ext_is_exception,
        };
        push(&mut self.w.rows.extensions, row)
    }

    /// O(1).
    fn record_representation(&mut self, representation: &'g RecordRepresentation) -> u32 {
        let row = match representation {
            RecordRepresentation::RecordRegular => RecordRepresentationRow::Regular,
            RecordRepresentation::RecordArray => RecordRepresentationRow::Array,
            RecordRepresentation::RecordUnboxed(b) => RecordRepresentationRow::Unboxed(*b),
            RecordRepresentation::RecordExtension => RecordRepresentationRow::Extension,
            RecordRepresentation::RecordInlined {
                name,
                representation,
            } => RecordRepresentationRow::Inlined {
                name: self.w.string(name),
                position: u32::try_from(representation.position).expect("constructor position"),
                layout: self.layout(representation.variant),
            },
        };
        push(&mut self.w.rows.record_representations, row)
    }

    /// O(constructors) the first time, then O(1): a layout row per layout
    /// of the graph, found by its offset in a dense table.
    fn layout(&mut self, layout: LayoutRef) -> u32 {
        let graph = self.graph;
        let offset = if graph.is_detached() {
            layout.0 as usize
        } else {
            assert!(layout.is_shared(), "a published layout is in the pool");
            (layout.shared_index() - graph.base()) as usize
        };
        if self.layout_rows[offset] != NONE {
            return self.layout_rows[offset];
        }
        let row = self.w.layout(&graph.layouts()[offset]);
        self.layout_rows[offset] = row;
        row
    }

    /// O(payload size): a payload with its location, if it has one.
    fn payload(&mut self, payload: &'g AttributePayload) -> u32 {
        let loc = match payload {
            AttributePayload::Deprecated {
                reason: Err(loc), ..
            } => self.loc(*loc),
            AttributePayload::SemanticString(payload) => match payload.semantic {
                Err(loc) => self.loc(loc),
                Ok(_) => NONE,
            },
            _ => NONE,
        };
        self.w.attribute_payload(payload, loc)
    }

    /// O(attributes and payloads): one contiguous range of attribute rows.
    fn attributes(&mut self, attributes: &'g [Attribute]) -> Range {
        let start = self.w.rows.attributes.len() as u32;
        for attribute in attributes {
            let row = AttributeRow {
                name: self.w.string(&attribute.attr_name.txt),
                payload: self.payload(&attribute.attr_payload),
                name_loc: self.loc(attribute.attr_name.loc),
                loc: self.loc(attribute.attr_loc),
            };
            self.w.rows.attributes.push(row);
        }
        tail(self.w.rows.attributes.len(), start)
    }

    /// O(the primitive's FFI description).
    fn primitive(&mut self, primitive: &'g PrimitiveDescription) -> u32 {
        let kind = match &primitive.prim_kind {
            PrimKind::KindIntrinsic => PrimitiveKindRow::Intrinsic,
            PrimKind::KindExternal(external) => PrimitiveKindRow::External(self.w.ffi(external)),
            PrimKind::KindInlineConst(constant) => {
                PrimitiveKindRow::Inline(self.w.inline_constant(constant))
            }
        };
        let row = PrimitiveRow {
            name: self.w.string(&primitive.prim_name),
            arity: primitive.prim_arity,
            kind,
            native_float: primitive.prim_native_float,
            from_constructor: primitive.prim_from_constructor,
        };
        push(&mut self.w.rows.primitives, row)
    }
}

/// O(1).
fn rec_status(status: OldRecStatus) -> RecStatus {
    match status {
        OldRecStatus::TrecNot => RecStatus::Not,
        OldRecStatus::TrecFirst => RecStatus::First,
        OldRecStatus::TrecNext => RecStatus::Next,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ident::IdentFlags;
    use crate::tc::steps;
    use crate::tc::template::RELATIVE;
    use crate::types::decl_loc::DeclLocTable;
    use crate::types::shared_store::{SharedGraphParts, SharedGraphPayloads};
    use crate::types::type_expr::TypeRefList;
    use crate::types::variant_runtime::ValueShape;
    use std::fmt::Write as _;

    #[test]
    fn work_item_sizes() {
        assert_eq!(std::mem::size_of::<Task<'static>>(), 16);
        assert_eq!(std::mem::size_of::<LidStep<'static>>(), 16);
        assert_eq!(std::mem::size_of::<Binder>(), 8);
        assert_eq!(std::mem::size_of::<(u32, u32)>(), 8);
    }

    fn value(name: &str, stamp: i32, ty: usize) -> SignatureItem {
        SignatureItem::SigValue(
            Ident::new(name, stamp, IdentFlags::NONE),
            ValueDescription {
                val_type: TypeExprRef::from_usize(ty),
                val_kind: ValueKind::ValReg,
                val_loc: DeclLoc::none(),
                val_attributes: Default::default(),
                val_path: None,
            },
        )
    }

    fn detached(nodes: Vec<(TypeDesc, i32)>, lists: Vec<TypeExprRef>) -> SharedGraph {
        SharedGraph::detached(SharedGraphParts {
            nodes,
            payloads: SharedGraphPayloads {
                lists,
                ..Default::default()
            },
            layouts: Vec::new(),
            locations: DeclLocTable::default(),
            carried: Default::default(),
        })
    }

    fn input<'a>(
        graph: &'a SharedGraph,
        signature: &'a Signature,
        names: &'a RwLock<AHashMap<u32, String>>,
    ) -> Input<'a> {
        Input {
            graph,
            signature,
            unit: "Test",
            deprecated: None,
            names,
            digest: [7; 32],
        }
    }

    #[test]
    fn actual_identity_08_exporter_keeps_its_shared_and_distinct_positions() {
        use crate::cmi::persistent_env::{InMemoryModuleInfo, ModuleRegistry};
        use crate::driver::{CompilerOptions, compile_source_in_process};
        let mut registry = ModuleRegistry::new();
        let mut options = CompilerOptions {
            nopervasives: true,
            ..Default::default()
        };
        let prelude = r#"
external ignore: 'a => unit = "%ignore"
external \"+": (int, int) => int = "%addint"
external \"==": ('a, 'a) => bool = "%equal"
"#;
        let compiled = compile_source_in_process(
            prelude,
            "FixturePrelude.res",
            "FixturePrelude",
            &options,
            &registry,
            false,
            None,
        )
        .expect("fixture prelude compiles");
        registry.register_module_arc(
            "FixturePrelude",
            compiled.pers_struct.unwrap(),
            InMemoryModuleInfo::new(
                "FixturePrelude.res".into(),
                compiled.is_pure,
                compiled.cmj_export_constants,
                false,
            ),
        );
        options.open_modules.push("FixturePrelude".into());
        // Read the actual exporter, unchanged; only its ordinary prelude is supplied.
        let source = include_str!(
            "../../../../tests/build_tests/super_errors_multi/fixtures/checker_identity_08/A.res"
        );
        let compiled =
            compile_source_in_process(source, "A.res", "A", &options, &registry, false, None)
                .expect("actual fixture exporter compiles");
        let unit = compiled.pers_struct.unwrap();
        unit.with_shared_graph(|published| {
            let old = &published.graph;
            let value = |name: &str| {
                published
                    .signature
                    .iter()
                    .find_map(|item| match item {
                        SignatureItem::SigValue(id, value) if id.name() == name => {
                            Some(value.val_type)
                        }
                        _ => None,
                    })
                    .expect("exported value")
            };
            let repr = |mut ty| loop {
                let desc = old.nodes()[old.node_offset(ty).unwrap()].desc;
                match desc {
                    TypeDesc::Tlink(next) => ty = next,
                    _ => break desc,
                }
            };
            let TypeDesc::Tarrow { args, ret } = repr(value("dup")) else {
                panic!("dup arrow")
            };
            let argument = old.args(args)[0].typ;
            let TypeDesc::Ttuple(elements) = repr(ret) else {
                panic!("dup tuple")
            };
            let repeated = old.list(elements);
            assert_eq!(repeated[0], repeated[1], "shared already in the exporter");
            assert_eq!(argument, repeated[0]);
            let TypeDesc::Ttuple(elements) = repr(value("two")) else {
                panic!("two tuple")
            };
            let distinct = old.list(elements);
            assert_ne!(
                distinct[0], distinct[1],
                "equal int occurrences are distinct"
            );
            let segment = from_old(Input {
                graph: old,
                signature: &published.signature,
                unit: "A",
                deprecated: None,
                names: &published.names,
                digest: [0; 32],
            });
            let pools = &segment.signature;
            let root = |name: &str| {
                let item = pools
                    .ordered_items
                    .iter()
                    .find(|item| {
                        if item.kind != SignatureKind::Value {
                            return false;
                        }
                        let name_index = pools.identifiers[item.ident as usize].name;
                        let range = pools.strings[name_index as usize];
                        &pools.bytes[range.start as usize..(range.start + range.len) as usize]
                            == name.as_bytes()
                    })
                    .expect("segment value");
                pools.roots[pools.values[item.declaration as usize].ty as usize]
            };
            let mut graph = segment.graph();
            let instance = |graph: &mut Graph, root: SchemeRoot| {
                let base = graph.instance(segment.templates[root.template as usize]);
                if root.ty.0 & RELATIVE != 0 {
                    Ty(base.0 + (root.ty.0 & !RELATIVE))
                } else {
                    root.ty
                }
            };
            let dup = instance(&mut graph, root("dup"));
            let arrow = graph.nodes[dup.0 as usize];
            assert_eq!(arrow.tag(), ARROW);
            let tuple = graph.nodes[arrow.a as usize];
            assert_eq!(tuple.tag(), TUPLE);
            let at = tuple.b as usize;
            assert_eq!(graph.lists[at], graph.lists[at + 1]);
            assert_eq!(graph.params[arrow.b as usize].ty, graph.lists[at]);
            let two = instance(&mut graph, root("two"));
            let tuple = graph.nodes[two.0 as usize];
            assert_eq!(tuple.tag(), TUPLE);
            let at = tuple.b as usize;
            assert_ne!(graph.lists[at], graph.lists[at + 1]);
        })
        .expect("fixture has a frozen graph");
        registry.register_module_arc(
            "A",
            unit,
            InMemoryModuleInfo::new(
                "A.res".into(),
                compiled.is_pure,
                compiled.cmj_export_constants,
                false,
            ),
        );
        let consumer = include_str!(
            "../../../../tests/build_tests/super_errors_multi/fixtures/checker_identity_08/B.res"
        );
        let error = match compile_source_in_process(
            consumer, "B.res", "B", &options, &registry, false, None,
        ) {
            Ok(_) => panic!("the actual fixture consumer must reject its final annotation"),
            Err(error) => format!("{error:?}"),
        };
        for observed in [
            "A.myint => A.myint",
            "((A.myint, A.myint)) => (A.myint, A.myint)",
            "((A.myint, int)) => (A.myint, int)",
        ] {
            assert!(error.contains(observed), "missing {observed:?}: {error}");
        }
    }

    #[test]
    fn unused_units_run_neither_converter_and_requests_are_shared_across_workers() {
        use crate::context::IdGenerator;
        use crate::driver::{CheckerChoice, CompilerOptions, compile_source_in_process};
        use std::sync::{Arc, Barrier};
        let options = CompilerOptions {
            nopervasives: true,
            checker: CheckerChoice::Old,
            ..Default::default()
        };
        let registry = crate::cmi::persistent_env::ModuleRegistry::new();
        let compile = |name: &str| {
            compile_source_in_process(
                "let value = 1",
                &format!("{name}.res"),
                name,
                &options,
                &registry,
                false,
                None,
            )
            .expect("unit compiles")
            .pers_struct
            .expect("published unit")
        };
        let used = compile("R2Used");
        let unused = compile("R2Unused");
        let ctx = crate::types::context::TypeContext::new(Arc::new(IdGenerator::new()));
        let world = ctx.world().clone();
        assert_eq!(world.conversion_counts(&used), [0, 0]);
        assert_eq!(world.conversion_counts(&unused), [0, 0]);
        crate::cmi::portable_types::internalize_pers_struct(unused.clone(), &ctx);
        assert_eq!(
            world.conversion_counts(&unused),
            [0, 0],
            "old loading runs no converter"
        );
        let barrier = Arc::new(Barrier::new(8));
        let workers: Vec<_> = (0..8)
            .map(|_| {
                let (world, unit, barrier) = (world.clone(), used.clone(), barrier.clone());
                std::thread::spawn(move || {
                    barrier.wait();
                    let segment = world
                        .converted_segment(&unit, || {
                            Ok(unit
                                .with_shared_graph(|published| {
                                    from_old(Input {
                                        graph: &published.graph,
                                        signature: &published.signature,
                                        unit: &unit.ps_name,
                                        deprecated: unit.ps_deprecated.as_deref(),
                                        names: &published.names,
                                        digest: published_digest(&unit),
                                    })
                                })
                                .expect("a source-built graph"))
                        })
                        .expect("converted segment");
                    let restored =
                        world.converted_old(&unit, || super::super::to_old::to_old(&segment));
                    assert!(Arc::ptr_eq(
                        &segment,
                        &world
                            .converted_segment(&unit, || panic!("from_old is run once"))
                            .unwrap()
                    ));
                    assert!(Arc::ptr_eq(
                        &restored,
                        &world.converted_old(&unit, || panic!("to_old is run once"))
                    ));
                    (segment, restored)
                })
            })
            .collect();
        let results: Vec<_> = workers
            .into_iter()
            .map(|worker| worker.join().unwrap())
            .collect();
        for (segment, restored) in &results {
            assert!(Arc::ptr_eq(segment, &results[0].0));
            assert!(Arc::ptr_eq(restored, &results[0].1));
        }
        check_published(&used, None, None).expect("cached conversions match the old text");
        check_published(&used, None, None).expect("repeated requests reuse both conversions");
        assert_eq!(world.conversion_counts(&used), [1, 1]);
        assert_eq!(world.conversion_counts(&unused), [0, 0]);
    }

    #[test]
    fn ten_thousand_deep_value_reads_each_old_node_once_on_a_two_mb_stack() {
        std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let mut nodes = vec![(TypeDesc::Tvar(None), GENERIC_LEVEL)];
                let mut lists = Vec::new();
                for i in 1..10000 {
                    let list = TypeRefList::from_parts(lists.len() as u32, 1);
                    lists.push(TypeExprRef::from_usize(i - 1));
                    nodes.push((TypeDesc::Ttuple(list), GENERIC_LEVEL));
                }
                let graph = detached(nodes, lists);
                let signature = vec![value("deep", 1, 9999)];
                let names = RwLock::new(AHashMap::default());
                let mut result = None;
                let count = steps::scope(|| result = Some(run(input(&graph, &signature, &names))));
                let (segment, visits) = result.unwrap();
                assert_eq!(visits.count, 10000);
                // 10,000 old reads, then publication: 10,000 captured nodes,
                // 9,999 list slots, 10,000 identity entries and two item steps.
                assert_eq!(count, 40001);
                assert!(count <= visits.count + 4 * visits.count);
                assert_eq!(segment.templates.len(), 1);
                assert_eq!(segment.template_nodes.len(), 10000);
                assert!(segment.nodes.is_empty());
                assert_eq!(segment.digest, [7; 32]);
                let root = segment.signature.roots[segment.signature.values[0].ty as usize];
                assert_eq!(
                    root,
                    SchemeRoot {
                        template: 0,
                        ty: Ty(RELATIVE)
                    }
                );
                let mut loaded = segment.graph();
                let instance = loaded.instance(segment.templates[0]);
                assert_eq!(loaded.nodes[instance.0 as usize].tag(), TUPLE);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn unresolved_longident_components_keep_their_diagnostic_indices() {
        let graph = detached(Vec::new(), Vec::new());
        let names = AHashMap::default();
        let mut convert = Convert::new(&graph, &names);
        let lid = Longident::Ldot(
            Box::new(Longident::Lident(StrIdx::from_raw(7))),
            StrIdx::from_raw(9),
        );
        let last = convert.longident(&lid);
        assert_eq!(convert.w.rows.longidents[0], LongidentRow::Unresolved(7));
        assert_eq!(convert.w.rows.longidents[last as usize],
            LongidentRow::UnresolvedDot { parent: 0, raw: 9 });
    }

    #[test]
    fn stamped_names_resolve_to_absolute_binders() {
        let graph = detached(Vec::new(), Vec::new());
        let names = AHashMap::default();
        let mut convert = Convert::new(&graph, &names);
        for stamp in 1..=10000 {
            let bound = convert.binder(
                Ident::new("original", stamp, IdentFlags::NONE),
                stamp as u32,
            );
            let path = convert.declared_path(None, bound);
            assert_eq!(convert.w.rows.paths[path as usize], PathRow::Ident(bound));
            convert.ident(Ident::new("renamed", stamp, IdentFlags::NONE), NONE);
        }
        convert.resolve_scopes();
        for (index, pair) in convert.w.rows.identifiers.chunks_exact(2).enumerate() {
            assert_eq!(pair[0].scope, index as u32 + 1);
            assert_eq!(pair[1].scope, pair[0].scope);
        }
    }

    fn id(name: &str, stamp: i32) -> Ident {
        Ident::new(name, stamp, IdentFlags::NONE)
    }

    fn module(name: &str, stamp: i32, items: Signature) -> SignatureItem {
        let declaration = crate::types::decl::ModuleDeclaration {
            md_type: ModuleType::MtySignature(std::sync::Arc::new(items)),
            md_attributes: Vec::new(),
            md_loc: DeclLoc::none(),
            md_path: None,
        };
        SignatureItem::SigModule(id(name, stamp), declaration, OldRecStatus::TrecNot)
    }

    /// `depth` modules, each in the one before it: `M { let v: M.t; M { .. } }`.
    /// Every `M` has stamp 1 and every `v` the graph's only node.
    fn copies_inside_each_other(depth: usize) -> (SharedGraph, Signature) {
        let node = TypeDesc::Tconstr {
            path: Path::pdot(Path::pident(id("M", 1)), "t"),
            args: TypeRefList::from_parts(0, 0),
            abbrev: crate::types::type_expr::AbbrevMemoRef::nil(),
        };
        let mut items = Vec::new();
        for _ in 0..depth {
            items = vec![module("M", 1, items), value("v", 2, 0)];
        }
        (detached(vec![(node, GENERIC_LEVEL)], Vec::new()), items)
    }

    /// The scope of the module that the type of each value names, and that of
    /// the module beside the value, by value.
    fn named_and_nearest(segment: &Segment) -> Vec<(u32, u32)> {
        let pools = &segment.signature;
        let mut graph = segment.graph();
        let mut out = Vec::new();
        for (at, item) in pools.ordered_items.iter().enumerate() {
            if item.kind != SignatureKind::Value {
                continue;
            }
            let root = pools.roots[pools.values[item.declaration as usize].ty as usize];
            let base = graph.instance(segment.templates[root.template as usize]);
            let ty = match root.ty.0 & RELATIVE {
                0 => root.ty,
                _ => Ty(base.0 + (root.ty.0 & !RELATIVE)),
            };
            let PathRow::Dot { parent, .. } = pools.paths[graph.nodes[ty.0 as usize].a as usize]
            else {
                panic!("a path below a module")
            };
            let PathRow::Ident(root) = pools.paths[parent as usize] else {
                panic!("an identifier")
            };
            let beside = pools.identifiers[pools.ordered_items[at - 1].ident as usize].scope;
            out.push((pools.identifiers[root as usize].scope, beside));
        }
        out
    }

    /// One node that two signatures share names the module of each.
    #[test]
    fn an_identifier_belongs_to_the_nearest_binder_of_its_stamp() {
        let (graph, signature) = copies_inside_each_other(3);
        let names = RwLock::new(AHashMap::default());
        let segment = from_old(input(&graph, &signature, &names));
        let found = named_and_nearest(&segment);
        assert_eq!(found.len(), 3);
        for (named, nearest) in &found {
            assert_eq!(named, nearest);
        }
        assert_ne!(found[0].0, found[1].0);
        // After the scope of an inner binder, the outer one is found again.
        let mut items = signature;
        items.push(value("after", 3, 0));
        let segment = from_old(input(&graph, &items, &names));
        let pools = &segment.signature;
        let outer = pools.identifiers[pools.ordered_items[0].ident as usize].scope;
        let named = (pools.identifiers.iter())
            .filter(|row| row.stamp == 1 && row.scope == outer)
            .count();
        assert_eq!(named, 2, "the binder, and the one node both values share");
    }

    /// Outside every binder of a stamp that has several, it names none of them.
    #[test]
    fn a_stamp_with_two_binders_names_neither_from_outside() {
        let (graph, _) = copies_inside_each_other(0);
        let copy = |name, stamp| module(name, stamp, vec![module("M", 1, Vec::new())]);
        let signature = vec![copy("A", 5), copy("B", 6), value("v", 2, 0)];
        let names = RwLock::new(AHashMap::default());
        let segment = from_old(input(&graph, &signature, &names));
        let rows = &segment.signature.identifiers;
        let scopes: Vec<u32> = (rows.iter())
            .filter(|row| row.stamp == 1)
            .map(|row| row.scope)
            .collect();
        assert_eq!(scopes.len(), 3);
        assert_eq!(scopes.iter().filter(|&&scope| scope == NONE).count(), 1);
    }

    /// Two reads of each node a unit with one binder a stamp has one of, whatever
    /// the depth: the binder is not searched for through the scopes.
    #[test]
    fn ten_thousand_binders_of_one_stamp_are_found_in_linear_steps() {
        std::thread::Builder::new()
            .stack_size(8 * 1024 * 1024)
            .spawn(|| {
                let names = RwLock::new(AHashMap::default());
                let visits = |depth: usize| {
                    let (graph, signature) = copies_inside_each_other(depth);
                    let mut result = None;
                    let count =
                        steps::scope(|| result = Some(run(input(&graph, &signature, &names))));
                    let (segment, visits) = result.unwrap();
                    assert_eq!(segment.signature.values.len(), depth);
                    // Freed from the outside in: its drop recurses otherwise.
                    let mut items = signature;
                    while let Some(SignatureItem::SigModule(_, declaration, _)) =
                        items.into_iter().next()
                    {
                        let ModuleType::MtySignature(inner) = declaration.md_type else {
                            unreachable!()
                        };
                        items = std::sync::Arc::into_inner(inner).unwrap();
                    }
                    (visits.count, count)
                };
                let (small, large) = (visits(1_000), visits(10_000));
                assert_eq!((small.0, large.0), (1_000, 10_000));
                assert!(large.1 <= 10 * small.1 + 10, "{small:?} {large:?}");
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn ten_thousand_items_share_one_non_generic_node() {
        let graph = detached(vec![(TypeDesc::Tvar(None), 3)], Vec::new());
        let signature: Signature = (0..10000).map(|i| value("weak", i + 1, 0)).collect();
        let names = RwLock::new(AHashMap::default());
        let segment = from_old(input(&graph, &signature, &names));
        assert_eq!(segment.nodes.len(), 1);
        assert_eq!(segment.templates.len(), 10000);
        assert!(segment.signature.roots.iter().all(|root| root.ty == Ty(0)));
        // A later item of the same name hides the earlier ones.
        // Identifier 0 is the unit's own, made first; then the binders.
        let weak = segment
            .lookup(segment.signature.identifiers[1].name)
            .unwrap();
        assert_eq!(weak.kind, ExportKind::Value);
        assert_eq!(weak.payload, 9999);
        assert_eq!(segment.children[0].len, 1);
    }

    #[test]
    fn a_multi_root_item_keeps_its_shared_parameter() {
        // type t<'a> = ('a, 'a): the parameter and both components are one node.
        let graph = detached(
            vec![
                (TypeDesc::Tvar(Some("a".into())), GENERIC_LEVEL),
                (
                    TypeDesc::Ttuple(TypeRefList::from_parts(0, 2)),
                    GENERIC_LEVEL,
                ),
            ],
            vec![TypeExprRef::from_usize(0), TypeExprRef::from_usize(0)],
        );
        let declaration = TypeDeclaration {
            type_params: vec![TypeExprRef::from_usize(0)],
            type_arity: 1,
            type_kind: TypeKind::TypeAbstract,
            type_private: PrivateFlag::Public,
            type_manifest: Some(TypeExprRef::from_usize(1)),
            type_variance: vec![crate::types::Variance::full()],
            type_newtype_level: None,
            type_loc: DeclLoc::none(),
            type_attributes: Vec::new(),
            type_immediate: false,
            type_representation: TypeRepresentation::Boxed,
            type_shape: ValueShape::Unstated,
            type_inlined_types: Vec::new(),
            type_path: None,
        };
        let signature = vec![SignatureItem::SigType(
            Ident::new("t", 1, IdentFlags::NONE),
            std::sync::Arc::new(declaration),
            OldRecStatus::TrecNot,
        )];
        let names = RwLock::new(AHashMap::default());
        let segment = from_old(input(&graph, &signature, &names));
        let decl = segment.type_declarations[0];
        assert_eq!(decl.flags & 16, 16);
        let pools = &segment.signature;
        let parameter = pools.roots[decl.params as usize];
        let manifest = pools.roots[decl.manifest as usize];
        assert_eq!(parameter.template, manifest.template);
        let mut loaded = segment.graph();
        let base = loaded.instance(segment.templates[parameter.template as usize]);
        let at = |root: SchemeRoot| Ty(base.0 + (root.ty.0 & !RELATIVE));
        let tuple = loaded.nodes[at(manifest).0 as usize];
        assert_eq!(tuple.tag(), TUPLE);
        let slots = tuple.b as usize;
        assert_eq!(loaded.lists[slots], at(parameter));
        assert_eq!(loaded.lists[slots + 1], at(parameter));
    }

    const SAMPLE: &str = r#"
type option<'a> = None | Some('a)
external \"++": (string, string) => string = "%string_concat"
type color = | @as("r") Red | @as(2) Green | Blue(int, string)
type point = {x: int, mutable y: int, @as("zed") z?: float}
type shape = [#circle(float) | #square]
type obj = {"name": string, "age": int}
type poly = {f: 'a. 'a => 'a}
@unboxed type wrapped = Wrapped(string)
exception Failed(string, int)
external length: string => int = "%string_length"
@module("m") external bound: int => int = "bound"
@deprecated("use other") let old = 1
let id = x => x
let pair = (x, y) => (x, y, x)
module Inner = {
  type t = int
}
module type Showable = {
  type t
  let show: t => string
}
module MakeShow = (S: Showable) => {
  let twice = (x: S.t) => S.show(x) ++ S.show(x)
}
type packed = module(Showable with type t = int)
"#;

    #[test]
    fn named_variant_constraint_keeps_parameter_names() {
        let source = r#"
type root = [#Root]
type channel<'a> = [root | #Value('a)]
type handle<'kind> constraint 'kind = [> root]
module Nested = {
  type accepted<'a, 'kind> = handle<[< channel<'a>] as 'kind>
}
"#;
        let options = crate::driver::CompilerOptions {
            nopervasives: true,
            ..Default::default()
        };
        let result = crate::driver::compile_source_in_process(
            source,
            "Constraint.res",
            "Constraint",
            &options,
            &crate::cmi::persistent_env::ModuleRegistry::new(),
            false,
            None,
        )
        .expect("compiles");
        check_published(&result.pers_struct.expect("published signature"), None, None)
            .expect("constraint parameter names match");
    }

    /// The class of an `@instanceOf` type is where `@module` and `@scope`
    /// say: the printed declaration names both, as the type printer does.
    #[test]
    fn an_instance_of_type_prints_its_module_and_scope() {
        let mut mismatches = Vec::new();
        for source in [
            "@module(\"./x.mjs\") @instanceOf(\"C\")\ntype c\n",
            "@scope(\"Lib\") @instanceOf(\"C\")\ntype c\n",
            "@module(\"./x.mjs\") @scope(\"shapes\") @instanceOf(\"C\")\ntype c\n",
            "@module(\"x\\\"y\") @scope((\"a\", \"new\")) @instanceOf(\"default\")\ntype c\n",
            "@instanceOf(\"Date\")\ntype c\n",
        ] {
            let options = crate::driver::CompilerOptions {
                nopervasives: true,
                ..Default::default()
            };
            let result = crate::driver::compile_source_in_process(
                source,
                "Class.res",
                "Class",
                &options,
                &crate::cmi::persistent_env::ModuleRegistry::new(),
                false,
                None,
            )
            .expect("compiles");
            if let Err(error) = check_published(&result.pers_struct.expect("published signature"), None, None) {
                mismatches.push(format!("{source}: {error}"));
            }
        }
        assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
    }

    /// One step an attribute and one a property of `@scope`.
    #[test]
    fn ten_thousand_attributes_and_scope_properties_print_in_linear_steps() {
        let mut source = String::new();
        for i in 0..10000 {
            let _ = write!(source, "@a{i} ");
        }
        source.push_str("@scope((");
        for i in 0..10000 {
            let _ = write!(source, "{}\"p{i}\"", if i == 0 { "" } else { ", " });
        }
        source.push_str(")) @instanceOf(\"C\")\ntype c\n");
        let options = crate::driver::CompilerOptions {
            nopervasives: true,
            ..Default::default()
        };
        let result = crate::driver::compile_source_in_process(
            &source,
            "Class.res",
            "Class",
            &options,
            &crate::cmi::persistent_env::ModuleRegistry::new(),
            false,
            None,
        )
        .expect("compiles");
        let unit = result.pers_struct.expect("published signature");
        check_published(&unit, None, None).expect("both printers agree");
        let ctx = crate::types::context::TypeContext::new(std::sync::Arc::new(
            crate::context::IdGenerator::new(),
        ));
        let segment = published_segment(&unit, &ctx).expect("converts");
        let mut text = String::new();
        let steps =
            crate::tc::steps::scope(|| text = crate::tc::canonical::canonical_signature(&segment));
        assert!(text.contains("p9998.p9999.C\")"), "{}", &text[..200]);
        // 10,001 attributes and 10,000 properties, plus the printers' own.
        assert!(steps <= 20001 + 16, "{steps}");
    }

    #[test]
    fn a_compiled_unit_converts_every_kind_of_item() {
        let options = crate::driver::CompilerOptions {
            nopervasives: true,
            ..Default::default()
        };
        let result = crate::driver::compile_source_in_process(
            SAMPLE,
            "Sample.res",
            "Sample",
            &options,
            &crate::cmi::persistent_env::ModuleRegistry::new(),
            false,
            None,
        )
        .expect("compiles");
        let unit = result.pers_struct.expect("the published signature");
        check_published(&unit, None, None).expect("independent canonical parity");
        unit.with_shared_graph(|published| {
            let segment = from_old(Input {
                graph: &published.graph,
                signature: &published.signature,
                unit: "Sample",
                deprecated: None,
                names: &published.names,
                digest: [0; 32],
            });
            check_sample(&segment, published.signature.len());
        })
        .expect("the sample publishes a frozen graph");
    }

    fn check_sample(segment: &Segment, items: usize) {
        let pools = &segment.signature;
        let text = |index: u32| {
            let range = pools.strings[index as usize];
            std::str::from_utf8(
                &pools.bytes[range.start as usize..(range.start + range.len) as usize],
            )
            .unwrap()
        };
        let find = |wanted: &str| {
            (0..pools.strings.len() as u32)
                .find(|&index| text(index) == wanted)
                .unwrap_or_else(|| panic!("no string {wanted:?}"))
        };
        assert!(
            segment
                .type_declarations
                .iter()
                .all(|decl| decl.path != NONE)
        );
        assert!(pools.values.iter().all(|decl| decl.path != NONE));
        assert!(pools.modules.iter().all(|decl| decl.path != NONE));
        assert_eq!(pools.signatures[0].len as usize, items);
        assert_eq!(text(pools.unit.unwrap().name), "Sample");
        let root = segment.children[0];
        let exported = |name: &str, kind: ExportKind| {
            let name = find(name);
            segment.items[root.start as usize..(root.start + root.len) as usize]
                .iter()
                .find(|item| item.name == name && item.kind == kind)
                .copied()
                .unwrap_or_else(|| panic!("no export {kind:?}"))
        };
        exported("id", ExportKind::Value);
        exported("color", ExportKind::Type);
        exported("Red", ExportKind::Constructor);
        exported("x", ExportKind::Label);
        exported("Inner", ExportKind::Module);
        exported("Showable", ExportKind::ModuleType);
        let failed = exported("Failed", ExportKind::Constructor);
        assert_ne!(failed.payload & EXTENSION_PAYLOAD, 0);
        let extras = &pools.descriptor_extras;
        assert!(extras.iter().any(|d| matches!(d, ExtraDescriptor::Object)));
        assert!(
            extras
                .iter()
                .any(|d| matches!(d, ExtraDescriptor::Field { .. }))
        );
        assert!(extras.iter().any(|d| matches!(d, ExtraDescriptor::Nil)));
        assert!(
            extras
                .iter()
                .any(|d| matches!(d, ExtraDescriptor::Variant(_)))
        );
        assert!(extras.iter().any(|d| matches!(d, ExtraDescriptor::Poly)));
        assert!(
            extras
                .iter()
                .any(|d| matches!(d, ExtraDescriptor::Univar(_)))
        );
        assert!(
            extras
                .iter()
                .any(|d| matches!(d, ExtraDescriptor::Package(_)))
        );
        assert!(
            pools
                .primitives
                .iter()
                .any(|p| matches!(p.kind, PrimitiveKindRow::External(_)))
        );
        assert!(pools.layouts.iter().any(|layout| layout.unboxed));
        assert!(!pools.deprecations.is_empty() || !pools.attributes.is_empty());
        // A functor's parameter and the paths through it share one scope.
        let functor = |row: &&IdentRow| {
            row.scope != NONE && row.scope != UNIT_SCOPE && row.scope & FUNCTOR_SCOPE != 0
        };
        let parameter = pools
            .identifiers
            .iter()
            .find(functor)
            .expect("a functor parameter");
        assert!(
            pools
                .identifiers
                .iter()
                .filter(functor)
                .filter(|row| row.scope == parameter.scope)
                .count()
                >= 2
        );
        // Every template instantiates through R1's kernel.
        let mut graph = segment.graph();
        for template in segment.templates.iter() {
            graph.instance(*template);
        }
        // pair: the first parameter and the first and third components are one node.
        let pair = pools.roots
            [pools.values[exported("pair", ExportKind::Value).payload as usize].ty as usize];
        let base = graph.instance(segment.templates[pair.template as usize]);
        let arrow = graph.nodes[(base.0 + (pair.ty.0 & !RELATIVE)) as usize];
        assert_eq!((arrow.tag(), arrow.arity()), (ARROW, 2));
        let x = graph.params[arrow.b as usize].ty;
        let tuple = graph.nodes[arrow.a as usize];
        assert_eq!((tuple.tag(), tuple.arity()), (TUPLE, 3));
        let slots = tuple.b as usize;
        assert_eq!(graph.lists[slots], x);
        assert_eq!(graph.lists[slots + 2], x);
        assert_ne!(graph.lists[slots + 1], x);
    }
    #[test]
    fn ten_thousand_fields_keep_shared_and_distinct_equal_cells() {
        std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                use crate::types::type_expr::MutabilityRef;
                let cells = [
                    MutabilityRef::new_persistent(MutableFlag::Immutable),
                    MutabilityRef::new_persistent(MutableFlag::Immutable),
                ];
                let mut nodes = vec![
                    (TypeDesc::Tvar(None), GENERIC_LEVEL),
                    (TypeDesc::Tnil, GENERIC_LEVEL),
                ];
                for i in 0..10000 {
                    nodes.push((
                        TypeDesc::Tfield {
                            name: format!("field{i}").into(),
                            mutability: cells[i % 2],
                            typ: TypeExprRef::from_usize(0),
                            rest: TypeExprRef::from_usize(i + 1),
                        },
                        GENERIC_LEVEL,
                    ));
                }
                nodes.push((
                    TypeDesc::Tobject {
                        fields: TypeExprRef::from_usize(10001),
                    },
                    GENERIC_LEVEL,
                ));
                let graph = detached(nodes, Vec::new());
                let signature = vec![value("object", 1, 10002)];
                let names = RwLock::new(AHashMap::default());
                let mut result = None;
                let count = steps::scope(|| result = Some(run(input(&graph, &signature, &names))));
                let (segment, visits) = result.unwrap();
                assert_eq!(visits.count, 10003);
                assert_eq!(count, 50012);
                assert!(count <= visits.count + 4 * visits.count);
                assert_eq!(&*segment.signature.mutabilities, &[false, false]);
                let mut previous = [NONE; 2];
                let mut fields = 0;
                for extra in &segment.signature.descriptor_extras {
                    if let ExtraDescriptor::Field { mutability, .. } = extra {
                        let parity = fields % 2;
                        if previous[parity] != NONE {
                            assert_eq!(*mutability, previous[parity]);
                        }
                        previous[parity] = *mutability;
                        fields += 1;
                    }
                }
                assert_eq!(fields, 10000);
                assert_ne!(
                    previous[0], previous[1],
                    "equal cell values do not merge identities"
                );
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
