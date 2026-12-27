//! R3 skeleton: the declaration facts unification asks for, expansion of
//! abbreviations and its two memos. Bodies are built by slices R3b and R3d
//! (CHECKER_REWRITE.md, "R3 as designed"); every signature, size and stated
//! cost here is fixed.
//!
//! A constructor node's `a` is a *type index*: a row of [`TypeTable`]. For a
//! graph made from a segment it is the segment's `paths` row
//! (bridge/from_old.rs), so two constructor nodes name the same type exactly
//! when their `a` are equal (`Path.same`).
//!
//! The memo of a constructor with arguments is list slot 0 of the node
//! (CHECKER_REWRITE 3.2), with [`MEMO_PRIVATE`] in the node's head when the
//! expansion was a private one. The memo of a nullary constructor is one row
//! of [`Memo::simple`] per type index, shared by every node of that type
//! (`simple_abbrevs`, compiler/ml/ctype.ml:197-202), and slot 0 of a nullary
//! node stays `NONE`.

use super::graph::{ARROW, CONSTR, GENERIC, LINK, NONE, Node, TUPLE, Ty, VAR};
use super::outside::Declines;
use super::segment::{
    DECL_PRIVATE, DeclarationKind, EXTENDED, ExtraDescriptor, PathRow, Segment, SignatureKind, UNIT_SCOPE,
};
use super::template::{Template, TemplatePools, slots};
use super::unify::{Checker, Clash, Frame, FrameKind};

/// [`TypeInfo::flags`]: the type has a manifest that expands publicly.
pub const ABBREV: u8 = 1;
/// The manifest is private: only [`ExpandMode::Opt`] expands it
/// (`expand_abbrev_opt`, compiler/ml/ctype.ml:1311).
pub const PRIVATE: u8 = 2;
/// The path is another spelling of the type `manifest` names (a type reached
/// through a module alias); it expands to a constructor node of that type
/// with the same arguments (compiler/ml/ctype.ml:1211-1214).
pub const ALIAS: u8 = 4;
/// A locally abstract type that an equation may refine (`is_newtype`,
/// `is_instantiable`; compiler/ml/ctype.ml:1862-1880). Read by R3h.
pub const NEWTYPE: u8 = 8;
/// A record, a variant or an open type (`expands_to_datatype`,
/// compiler/ml/ctype.ml:1887). Read by R3h.
pub const DATATYPE: u8 = 16;
/// The manifest's template has a constructor with arguments whose type has
/// [`ABBREV`], [`PRIVATE`] or [`ALIAS`]: an expansion of this type makes
/// nodes that inherit memo entries ([`Chains`]; CHECKER_REWRITE 8.6,
/// decision 26). Set on every row of the type (the identifier's and the
/// path's through the unit) once the rows of its recursive group exist
/// ([`TypeTable::mark_manifests`]). A type without it never reads or
/// writes [`Chains`]: the test of this bit, on the row an expansion has
/// already loaded, is all it pays.
pub const INHERITS: u8 = 32;
/// The manifest's template has an object field whose row ends in a
/// variable of the template (`rows::template_has_open_row`): an expansion
/// of this type duplicates mutability cells (`dup_mutability`,
/// compiler/ml/btype.ml:462-472; CHECKER_REWRITE 8.6, decision 27). Set
/// with [`INHERITS`], in the same pass over the template
/// ([`TypeTable::mark_manifests`]). (R3e)
pub const OPEN_ROW: u8 = 64;
/// The path is a bare identifier for the unit being checked: one of its
/// own types or a predefined type (`in_current_module`,
/// compiler/ml/ctype.ml:1870-1872: `Pident`). With no [`NEWTYPE`] such a
/// type is `non_aliasable`: no equation refines it and it is compatible
/// with no other type ([`TypeTable::non_aliasable`]). Set by the caller
/// that owns the table, with [`TypeTable::set_local`] (R5a; the tests of
/// R3h): [`TypeTable::from_segment`] does not set it, since a segment
/// does not say whether it is the unit being checked or one it imports,
/// whose types are paths through a module. Read by R3h.
pub const LOCAL: u8 = 128;
/// [`TypeInfo::reserved`]: a predefined type (`in_pervasives`,
/// compiler/ml/ctype.ml:1374: a bare identifier that `Predef` binds).
/// With no manifest such a type is contractive
/// ([`TypeTable::contractive`]). Set by the caller that owns the table,
/// with [`TypeTable::set_predefined`] (R5a; the tests of R3h):
/// [`TypeTable::from_segment`] does not set it. Read by R3h.
pub const PREDEF: u8 = 1;
/// [`TypeInfo::reserved`]: the declared parameters of the type are
/// pairwise distinct variables, so an instance of them
/// (`instance_list decl.type_params`, compiler/ml/ctype.ml:891-894)
/// binds no argument to another and to no structure. Set by the caller
/// that owns the table (`decl::Decls::predefine`, `decl::Decls::install`;
/// R5a), over ALL parameters of the declaration, with no limit of 32.
/// Not set by [`TypeTable::from_segment`], and absent from the abstract
/// row of a type the table does not have: a type without the bit takes
/// the road that instantiates the parameters (`Annot::unify_params` of
/// `walk/typetexp.rs`). Not what [`TypeTable::constrained`] answers:
/// `type t<'a, 'b> = int constraint 'a = 'b` has two parameters that
/// are one variable, so no parameter is constrained and the bit is
/// clear (CHECKER_REWRITE 10.2, decision 5). Read by the annotation
/// walk only, on the row it has loaded.
pub const PLAIN_PARAMS: u8 = 2;
/// [`TypeInfo::reserved`]: `type_immediate` of the type
/// (compiler/ml/types.ml). Written by `decl::Decls::predefine` for the
/// predefined types; R5a-7, whose fixpoint reads it, writes it for a
/// declaration of the unit.
pub const IMMEDIATE_TYPE: u8 = 4;
/// [`TypeInfo::reserved`]: the type is `M.t#row`, the abstract type a fixed
/// row type `M.t` ends in (`is_constr_row ~allow_ident:false`,
/// compiler/ml/btype.ml:218-223: a path through a module, so not a type of
/// the unit being checked). [`TypeTable::row_owners`] has `M.t`. Set with
/// [`TypeTable::set_row_owner`] by the slice that builds and reads fixed
/// row types (R6b); no table has it before.
pub const ROW_TYPE: u8 = 8;
/// [`TypeInfo::reserved`]: the expansion of the type takes what it needs of
/// the arguments by the type's [`Projected`] rows and unifies nothing
/// (`Checker::project`). On an abbreviation without [`PLAIN_PARAMS`], once
/// every use of it is known to be an instance of its declaration: an
/// annotation makes its uses so (`Annot::unify_params`), and step 18 has
/// checked those of its own group. Written by `Decls::install_projection`.
/// (R5a-8)
pub const PROJECTS: u8 = 16;
/// Head flag of a constructor node whose slot 0 holds a private expansion
/// (`Mcons (Private, ..)`, compiler/ml/btype.ml:612). Bit 4 is
/// `segment::EXTENDED`.
pub const MEMO_PRIVATE: u32 = 1 << 5;
/// Head flag of a use of an abbreviation in the parameters of a declaration
/// whose expansion clashes there, with the most general arguments it can have
/// (`Decls::settle_parameters`): the expansion of every instance of it clashes
/// too. A copy keeps the flag. Without it each of n declarations that need the
/// next would find the same clash at the end of the chain. (R5a-8)
pub const CLASHES: u32 = 1 << 6;

/// Where the level of a type's scope is, not the level: a row of
/// `TypeTable::scopes`, from 1 on. The types of one structure share a row, and so do
/// the types spelled through one alias, so that a level found later (`close_weak`)
/// is written once and is that of a type made before or after. (R6d;
/// CHECKER_REWRITE.md 10.28, decision 299)
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Scope(u32);

impl Scope {
    /// No scope: what a type of another unit and a predefined one has.
    pub const NONE: Scope = Scope(0);
}

/// What expansion and unification read about one type constructor. One row
/// per type index, read with one indexed load.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct TypeInfo {
    /// A [`TypeTable::manifests`] row, or the target type index for
    /// [`ALIAS`], or `NONE`.
    pub manifest: u32,
    /// The level below which a node of this type may not be lowered
    /// (`get_level`, compiler/ml/ctype.ml:562): [`TypeTable::level_of`] it.
    pub scope: Scope,
    /// A [`TypeTable::newtypes`] row or `NONE`.
    pub newtype: u32,
    pub arity: u16,
    pub flags: u8,
    /// Bit 0 is [`PREDEF`], bit 1 [`PLAIN_PARAMS`], bit 2
    /// [`IMMEDIATE_TYPE`], bit 3 [`ROW_TYPE`], bit 4 [`PROJECTS`]; the others
    /// are zero. The name is the
    /// one the field had while it held nothing: rows are built by it
    /// outside this module (benches/tc_kernel.rs).
    pub reserved: u8,
}

/// The scheme an expansion instantiates: the parameters and the body are
/// roots of one template, so a parameter that occurs in the body is one node
/// (`instance_parameterized_type`, compiler/ml/ctype.ml:982).
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Manifest {
    pub template: Template,
    /// First of `arity` consecutive [`TypeTable::roots`] entries.
    pub params: u32,
    /// The body, as a template reference (bit 30: relative to the instance).
    pub body: Ty,
}

/// One step from the arguments of a use to what the body of its abbreviation
/// holds of them: an argument, or a child of what an earlier row of the same
/// type found, expanded. 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Projected {
    /// The row it is a child of, counted from the type's first, or `NONE`
    /// for an argument.
    pub parent: u32,
    /// The position of the argument or the child.
    pub at: u32,
    /// The node of the structure the children of this one are taken from
    /// (`Graph::template_nodes`), or `NONE` when no row asks for one.
    pub shape: u32,
    /// The node of the body it stands for, counted from the first of the
    /// template, or `NONE`.
    pub node: u32,
}

/// An expansion under way in `Checker::project`: the next of its rows, and
/// where what they found starts in [`Checker::projected`]. 16 bytes.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Projection {
    /// The use, a constructor node.
    ty: Ty,
    /// The first node of the instance of its manifest.
    base: u32,
    row: u32,
    found: u32,
}

/// `type_newtype_level` of a locally abstract type (compiler/ml/ctype.ml:562-569).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Newtype {
    pub level: u32,
    pub expansion_level: u32,
}

/// Dense declaration facts, indexed by type index. A type index past the end
/// of `rows` is an abstract type with no scope.
#[derive(Default)]
pub struct TypeTable {
    pub rows: Vec<TypeInfo>,
    pub manifests: Vec<Manifest>,
    pub roots: Vec<Ty>,
    pub newtypes: Vec<Newtype>,
    /// Per row of `rows`: the first of its `arity` bytes of `occurs`, or
    /// `NONE` for a type whose declaration the table does not have.
    pub variances: Vec<u32>,
    /// One byte per parameter of a declared type: its `Variance.t`
    /// (compiler/ml/types.ml:101-111; `decl_properties` names the bits).
    /// [`MAY_POS`] and [`MAY_NEG`] are what `Variance.get_upper` reads (125),
    /// and one of them is set when the type uses the parameter
    /// (compiler/ml/ctype.ml:1596; CHECKER_REWRITE 8.6, decision 121; whole
    /// since R5a-7: 10.17).
    pub occurs: Vec<u8>,
    /// The level of each [`Scope`] but [`Scope::NONE`]; 0 while nothing can be older
    /// than its types.
    scopes: Vec<u32>,
    /// Number of `scopes` with a level: when 0, lowering never tests a
    /// scope ([`Checker::lower`]).
    pub scoped: u32,
    /// Per row of `rows`: bit `i` is set when parameter `i` is injective
    /// (`Variance.(mem Inj)`). Empty, or shorter than `rows`, for types
    /// without an injective parameter ([`TypeTable::injective`]). Filled
    /// by the caller that owns the table (R5a). (R3h)
    pub injective_bits: Vec<u32>,
    /// Per row of `rows`: bit `i` is set when parameter `i` of the
    /// declaration is not a variable (a constrained parameter: `not
    /// (is_Tvar (repr tv))` over `type_params`, compiler/ml/ctype.ml:
    /// 1517-1523). Empty, or shorter than `rows`, for types whose
    /// parameters are all variables ([`TypeTable::constrained`]). Filled
    /// by the caller that owns the table (R5a). (R3h)
    pub constrained_bits: Vec<u32>,
    /// `[M.t#row, M.t]` for each type with [`ROW_TYPE`], by the first.
    pub row_owners: Vec<[u32; 2]>,
    /// Whether a recursive group is open: from `Decls::enter` to
    /// `Decls::install` an abbreviation of the group has a body that is no
    /// instance, but a node of the unit. Read by the occurrence test
    /// (`Checker::reaches`). (R5a-3)
    pub open_group: bool,
    /// Whether a type the unit knows has parameters that are not distinct
    /// variables, so that an expansion unifies them with their arguments
    /// (`Checker::expand_on_frames`).
    pub unifies_params: bool,
    /// While a group is open: the last expansion and the number of nodes
    /// after it, when no type below it holds itself. `Checker::subst_plain`
    /// reads it when it expands that very type next.
    pub acyclic: [u32; 2],
    /// The rows of the types with [`PROJECTS`], and by type index the first
    /// of a type's and how many; a type beyond the end has none. (R5a-8)
    pub projected: Vec<Projected>,
    pub projected_of: Vec<[u32; 2]>,
}

impl TypeTable {
    /// A new scope of `level`, 0 for one that has none yet. O(1) amortized.
    pub fn add_scope(&mut self, level: u32) -> Scope {
        self.scopes.push(level);
        self.scoped += u32::from(level != 0);
        Scope(self.scopes.len() as u32)
    }

    /// The scopes made since `first`, itself included, that have no level have `level`
    /// from now on. 1 step each.
    pub fn close_scopes(&mut self, first: Scope, level: u32) {
        debug_assert!(level != 0 && first != Scope::NONE);
        for known in &mut self.scopes[first.0 as usize - 1..] {
            #[cfg(test)]
            super::steps::tick();
            if *known == 0 {
                *known = level;
                self.scoped += 1;
            }
        }
    }

    /// The level of a type's scope, 0 for none. O(1): no load for [`Scope::NONE`].
    #[inline]
    pub fn level_of(&self, row: TypeInfo) -> u32 {
        match row.scope {
            Scope::NONE => 0,
            Scope(at) => self.scopes[at as usize - 1],
        }
    }

    /// The type `type_index` alone has a scope of `level`. O(1).
    #[cfg(test)]
    pub fn give_level(&mut self, type_index: u32, level: u32) {
        let scope = self.add_scope(level);
        self.rows[type_index as usize].scope = scope;
    }

    /// `row` is the abstract type the fixed row type `owner` of another unit ends
    /// in ([`ROW_TYPE`]). A program can name `t#row` before `t` through another
    /// type that has it, so the rows need not come in order. O(1) for the
    /// latest one, else a search and the rows after it.
    pub fn set_row_owner(&mut self, row: u32, owner: u32) {
        self.rows[row as usize].reserved |= ROW_TYPE;
        let at = self.row_owners.binary_search_by_key(&row, |pair| pair[0]);
        if let Err(at) = at {
            self.row_owners.insert(at, [row, owner]);
        }
    }

    /// O(1) amortized: the row of [`TypeTable::constrained_bits`] of a type.
    pub(super) fn set_constrained(&mut self, type_index: u32, bits: u32) {
        let at = type_index as usize;
        if at >= self.constrained_bits.len() {
            self.constrained_bits.resize(at + 1, 0);
        }
        self.constrained_bits[at] = bits;
    }

    /// One load for a type without [`ROW_TYPE`], else a binary search: the
    /// type whose row type `ty` is, or `NONE`.
    pub fn row_owner(&self, ty: u32) -> u32 {
        match self.rows.get(ty as usize) {
            Some(row) if row.reserved & ROW_TYPE != 0 => {
                let at = self.row_owners.binary_search_by_key(&ty, |pair| pair[0]).expect("an owner for each");
                self.row_owners[at][1]
            }
            _ => NONE,
        }
    }

    /// O(paths + type declarations + strings of the segment), no hashing:
    /// one dense row per segment string ([`own_types`]), then one pass with a
    /// row per `paths` row; the rows of the unit's own type declarations
    /// carry their arity, [`ABBREV`]/[`PRIVATE`]/[`DATATYPE`] and a manifest
    /// whose template is the declaration's item template
    /// (bridge/from_old.rs, "Schemes"). Templates stay in the segment's
    /// graph (`Segment::graph`). (R3b)
    ///
    /// A `paths` row names one of the unit's own declarations when it is an
    /// identifier whose scope is the `ordered_items` index of a type item
    /// (`IdentRow::scope`; equal stamps, compiler/ext/ident.ml:75), or a
    /// path through the unit itself (`Case.t`, which is how the published
    /// types of a unit name its own types) whose name is a type item of the
    /// unit's signature. That join is on a string index, so it reads the
    /// dense row per segment string. Every other row (predefined
    /// types, other units' types, a path through a module) is an abstract
    /// type here. The scope is 0 for every row: a segment's types are bound
    /// before any level a check reaches.
    pub fn from_segment(segment: &Segment) -> TypeTable {
        let pools = &segment.signature;
        let mut table = TypeTable {
            rows: Vec::with_capacity(pools.paths.len()),
            ..TypeTable::default()
        };
        let by_name = own_types(segment);
        for path in pools.paths.iter() {
            #[cfg(test)]
            super::steps::tick();
            let declaration = own_declaration(segment, &by_name, *path);
            let row = match declaration {
                Some(declaration) => table.declaration_row(segment, declaration),
                None => ABSTRACT,
            };
            table.rows.push(row);
            // The variance of the declaration's parameters, for the two
            // walks that read it ([`TypeTable::may_occur`]).
            let details =
                declaration.and_then(|declaration| pools.type_details.get(declaration as usize));
            let variance = match details {
                Some(details) if row.arity != 0 => {
                    let range = details.variance;
                    let start = table.occurs.len() as u32;
                    let bytes =
                        &pools.variance[range.start as usize..(range.start + range.len) as usize];
                    table.occurs.extend_from_slice(bytes);
                    start
                }
                _ => NONE,
            };
            table.variances.push(variance);
        }
        table.mark_manifests(segment);
        table
    }

    /// O(arity): the row of type declaration `declaration` of the segment,
    /// appending its manifest and its parameter roots. A manifest expands
    /// publicly unless the type is private and abstract
    /// (`Env.find_type_expansion`, compiler/ml/env.ml:944-957; a private row
    /// type, `Btype.has_constr_row`, is R3f's).
    fn declaration_row(&mut self, segment: &Segment, declaration: u32) -> TypeInfo {
        let pools = &segment.signature;
        let decl = segment.type_declarations[declaration as usize];
        let mut flags = 0;
        if decl.kind != DeclarationKind::Abstract {
            flags |= DATATYPE;
        }
        let newtype = if decl.flags & DECL_NEWTYPE != 0 {
            let details = pools.type_details[declaration as usize];
            self.newtypes.push(Newtype {
                level: details.newtype_level,
                expansion_level: details.scope_level,
            });
            flags |= NEWTYPE;
            self.newtypes.len() as u32 - 1
        } else {
            NONE
        };
        let manifest = if decl.manifest == NONE {
            NONE
        } else {
            let private = decl.flags & DECL_PRIVATE != 0;
            flags |= if private && decl.kind == DeclarationKind::Abstract {
                PRIVATE
            } else {
                ABBREV
            };
            let body = pools.roots[decl.manifest as usize];
            let params = self.roots.len() as u32;
            for index in 0..u32::from(decl.arity) {
                #[cfg(test)]
                super::steps::tick();
                self.roots.push(pools.roots[(decl.params + index) as usize].ty);
            }
            self.manifests.push(Manifest {
                template: segment.templates[body.template as usize],
                params,
                body: body.ty,
            });
            self.manifests.len() as u32 - 1
        };
        TypeInfo {
            manifest,
            scope: Scope::NONE,
            newtype,
            arity: decl.arity,
            flags,
            reserved: 0,
        }
    }

    /// Set [`INHERITS`] (R3m) and [`OPEN_ROW`] (R3e) on the rows of a
    /// segment's table: [`TypeTable::mark_rows`] of every row over the
    /// segment's own template pools. Called once, at the end of
    /// [`TypeTable::from_segment`], when every row exists: a manifest names
    /// later declarations of its recursive group.
    pub fn mark_manifests(&mut self, segment: &Segment) {
        self.mark_rows(
            0..self.rows.len(),
            &segment.template_nodes,
            &segment.template_lists,
            &segment.template_pools,
            &segment.signature.descriptor_extras,
        );
    }

    /// Set [`INHERITS`] and [`OPEN_ROW`] on the rows `rows`: one pass over
    /// those that have a manifest (not an [`ALIAS`]), and for each one pass
    /// over the nodes of its template in the pools given (`Template::nodes`
    /// and `node_len`). `INHERITS`: a constructor with arguments whose row
    /// has [`ABBREV`], [`PRIVATE`] or [`ALIAS`]. `OPEN_ROW`: a field node
    /// (`TUPLE | EXTENDED` whose `descriptors` row is a field) whose slot 1
    /// in the template's own slots (`template::slots`) is a reference with
    /// bit 30 to a `VAR` node of the template. The pass over one template
    /// stops when it has both. O(rows + nodes of the manifests' templates),
    /// one `TypeInfo` load per constructor with arguments, one list load
    /// per field, no allocation. The two callers are the two owners of a
    /// table: [`TypeTable::mark_manifests`] over a segment's pools,
    /// `decl::Decls::mark_group` over the graph's.
    pub(super) fn mark_rows(
        &mut self,
        rows: std::ops::Range<usize>,
        template_nodes: &[Node],
        template_lists: &[Ty],
        template_pools: &[TemplatePools],
        descriptors: &[ExtraDescriptor],
    ) {
        for index in rows {
            let row = self.rows[index];
            if row.manifest == NONE || row.flags & ALIAS != 0 {
                continue;
            }
            let template = self.manifests[row.manifest as usize].template;
            let start = template.nodes as usize;
            let nodes = &template_nodes[start..start + template.node_len as usize];
            // The template's slots, taken at its first extended node: a
            // manifest without one reads no slot.
            let mut own = None;
            for &node in nodes {
                #[cfg(test)]
                super::steps::tick();
                let flag = if node.tag() == CONSTR {
                    let inherits = node.arity() != 0
                        && self.info(node.a).flags & (ABBREV | PRIVATE | ALIAS) != 0;
                    if inherits { INHERITS } else { 0 }
                } else if node.head & EXTENDED != 0
                    && super::rows::ends_open_row(
                        nodes,
                        own.get_or_insert_with(|| slots(template_lists, template_pools, template)),
                        descriptors,
                        node,
                    )
                {
                    OPEN_ROW
                } else {
                    0
                };
                self.rows[index].flags |= flag;
                if self.rows[index].flags & (INHERITS | OPEN_ROW) == INHERITS | OPEN_ROW {
                    break;
                }
            }
        }
    }

    /// O(1): whether `occur_univar` and `univars_escape` visit argument
    /// `parameter` of a constructor of type `type_index`
    /// (`Variance.(mem May_pos v || mem May_neg v)`, compiler/ml/ctype.ml:
    /// 1591-1599, 1639-1647): true for a type whose declaration the table
    /// does not have (`with Not_found -> List.iter (occur_rec bound) tl`),
    /// which is every type of another unit until R5a fills its rows. Two
    /// bounds tests and two loads. (R3g)
    #[inline]
    pub fn may_occur(&self, type_index: u32, parameter: u32) -> bool {
        match self.variances.get(type_index as usize) {
            Some(&start) if start != NONE => {
                self.occurs[(start + parameter) as usize] & MAY_OCCUR != 0
            }
            _ => true,
        }
    }

    /// `Variance.(mem May_weak)` of parameter `parameter` of the type
    /// (compiler/ml/ctype.ml:649-658): true for a type whose declaration the
    /// table does not have (`may_inv`). O(1): two bounds tests and two loads.
    /// (R5b-1)
    #[inline]
    pub fn weak(&self, type_index: u32, parameter: u32) -> bool {
        match self.variances.get(type_index as usize) {
            Some(&start) if start != NONE => {
                let bits = self.occurs[(start + parameter) as usize];
                bits & super::decl_properties::MAY_WEAK != 0
            }
            _ => true,
        }
    }

    /// `Variance.get_upper v` (compiler/ml/types.ml:125) of parameter
    /// `parameter` of the type: `(co, cn)`, whether it may occur
    /// positively and whether it may occur negatively; `None` for a type
    /// whose declaration the table does not have (`Env.find_type`'s
    /// `Not_found`, compiler/ml/ctype.ml:3703-3704, 3500), which is every
    /// type of another unit until R5a fills its rows. O(1): two bounds
    /// tests and two loads. (R3j)
    #[inline]
    pub fn upper(&self, type_index: u32, parameter: u32) -> Option<(bool, bool)> {
        match self.variances.get(type_index as usize) {
            Some(&start) if start != NONE => {
                let bits = self.occurs[(start + parameter) as usize];
                Some((bits & MAY_POS != 0, bits & MAY_NEG != 0))
            }
            _ => None,
        }
    }

    /// `Variance.(mem Inj)` of parameter `parameter` of the type
    /// (compiler/ml/ctype.ml:2361, 2018): bit `parameter` of
    /// `injective_bits[type_index]`; a type past the end of that table
    /// and a parameter past the 32nd are not injective. O(1): one bounds
    /// test and one load. (R3h; CHECKER_REWRITE 8.9, decision 66)
    #[inline]
    pub fn injective(&self, type_index: u32, parameter: u32) -> bool {
        match self.injective_bits.get(type_index as usize) {
            Some(&bits) => parameter < 32 && bits >> parameter & 1 != 0,
            None => false,
        }
    }

    /// Whether parameter `parameter` of the declaration of the type is
    /// not a variable (compiler/ml/ctype.ml:1517-1523): bit `parameter`
    /// of `constrained_bits[type_index]`; a type past the end of that
    /// table has variables only, and a parameter past the 32nd reads as
    /// constrained (the strict walk of
    /// `Checker::non_recursive_abbrev` visits more, never less). O(1):
    /// one bounds test and one load. (R3h; CHECKER_REWRITE 8.9, decision
    /// 67)
    #[inline]
    pub fn constrained(&self, type_index: u32, parameter: u32) -> bool {
        match self.constrained_bits.get(type_index as usize) {
            Some(&bits) => parameter >= 32 || bits >> parameter & 1 != 0,
            None => false,
        }
    }

    /// Forget the unit (`Checker::reset`): every pool cut back to the
    /// worker's predefined types, O(1) a pool. `scopes` are those of the
    /// unit: no predefined type has a scope, and none is a row type. (R5a-3)
    pub(super) fn reset(&mut self, prefix: &super::unify::Prefix) {
        let TypeTable {
            rows,
            manifests,
            roots,
            newtypes,
            variances,
            occurs,
            scopes,
            scoped,
            injective_bits,
            constrained_bits,
            row_owners,
            open_group,
            unifies_params,
            acyclic,
            projected,
            projected_of,
        } = self;
        rows.truncate(prefix.rows as usize);
        manifests.truncate(prefix.manifests as usize);
        roots.truncate(prefix.roots as usize);
        newtypes.truncate(prefix.newtypes as usize);
        variances.truncate(prefix.variances as usize);
        occurs.truncate(prefix.occurs as usize);
        scopes.clear();
        *scoped = 0;
        row_owners.clear();
        *open_group = false;
        *unifies_params = false;
        *acyclic = [NONE, 0];
        // No predefined type has a parameter that is no variable.
        projected.clear();
        projected_of.clear();
        injective_bits.truncate(prefix.injective_bits as usize);
        constrained_bits.truncate(prefix.constrained_bits as usize);
    }

    /// O(1): `type_index` is a bare identifier for the unit being checked
    /// ([`LOCAL`]). One bounds test and one byte written.
    pub fn set_local(&mut self, type_index: u32) {
        self.rows[type_index as usize].flags |= LOCAL;
    }

    /// O(1): `type_index` is a predefined type ([`PREDEF`]). One bounds
    /// test and one byte written.
    pub fn set_predefined(&mut self, type_index: u32) {
        self.rows[type_index as usize].reserved |= PREDEF;
    }

    /// `is_contractive env p` (compiler/ml/ctype.ml:1371-1375) for a row:
    /// a data type ([`DATATYPE`]), or a predefined type ([`PREDEF`])
    /// without a manifest (none of [`ABBREV`], [`PRIVATE`], [`ALIAS`]).
    /// A type without a row is not contractive (`with Not_found ->
    /// false`): [`TypeTable::info`] answers the abstract row for it,
    /// which has neither bit. O(1), no load. Read in pattern mode only:
    /// by the occurrence test of a variable and by
    /// `Checker::non_recursive_abbrev`. (R3h; CHECKER_REWRITE 8.9,
    /// decisions 67 and 69)
    #[inline]
    pub fn contractive(row: TypeInfo) -> bool {
        row.flags & DATATYPE != 0
            || (row.reserved & PREDEF != 0 && row.flags & (ABBREV | PRIVATE | ALIAS) == 0)
    }

    /// `non_aliasable p decl` (compiler/ml/ctype.ml:1870-1872) for a
    /// row: a bare identifier that is not a locally abstract type. O(1),
    /// no load.
    #[inline]
    pub fn non_aliasable(row: TypeInfo) -> bool {
        row.flags & (LOCAL | NEWTYPE) == LOCAL
    }

    /// `is_instantiable env p` (compiler/ml/ctype.ml:1874-1881) for the
    /// type of a constructor node WITHOUT arguments: the type has a row
    /// (`Env.find_type` did not raise), is abstract (not [`DATATYPE`]),
    /// has no manifest (none of [`ABBREV`], [`PRIVATE`], [`ALIAS`]: a
    /// private abstract type always has one, so `type_private = Public`
    /// follows) and is not [`TypeTable::non_aliasable`]. `type_arity = 0`
    /// is the node's own arity. One bounds test and one row load. A type
    /// an equation refined has [`ABBREV`] and is no longer instantiable,
    /// as its local constraint has a manifest. (R3h)
    #[inline]
    pub fn instantiable(&self, type_index: u32) -> bool {
        match self.rows.get(type_index as usize) {
            Some(&row) => {
                row.flags & (DATATYPE | ABBREV | PRIVATE | ALIAS) == 0 && !Self::non_aliasable(row)
            }
            None => false,
        }
    }

    /// O(1): one bounds test and one 16-byte load. (R3b)
    #[inline]
    pub fn info(&self, type_index: u32) -> TypeInfo {
        match self.rows.get(type_index as usize) {
            Some(&row) => row,
            None => ABSTRACT,
        }
    }
}

/// The bits of a stored variance that say the parameter may occur
/// positively or negatively (`Variance::bits`, types/variance.rs:
/// `MayPos` is 1 and `MayNeg` is 2; `tests::sizes` checks it against
/// `Variance::get_upper`).
pub(super) const MAY_OCCUR: u8 = MAY_POS | MAY_NEG;
/// A byte of [`TypeTable::occurs`]: the parameter may occur positively
/// (`May_pos`, compiler/ml/types.ml:105).
pub const MAY_POS: u8 = 1;
/// A byte of [`TypeTable::occurs`]: the parameter may occur negatively
/// (`May_neg`, compiler/ml/types.ml:106).
pub const MAY_NEG: u8 = 2;

/// The row of a type with no manifest and no scope.
const ABSTRACT: TypeInfo = TypeInfo {
    manifest: NONE,
    scope: Scope::NONE,
    newtype: NONE,
    arity: 0,
    flags: 0,
    reserved: 0,
};

/// `TypeDecl::flags` bits (bridge/from_old.rs, "Metadata").
const DECL_NEWTYPE: u8 = 8;

/// O(1): the `type_declarations` row a `paths` row names, when it is an
/// identifier bound by a type item of the segment, or a path through the
/// unit itself whose name `by_name` maps to a declaration.
fn own_declaration(segment: &Segment, by_name: &[u32], path: PathRow) -> Option<u32> {
    let pools = &segment.signature;
    match path {
        PathRow::Ident(ident) => {
            let scope = pools.identifiers[ident as usize].scope;
            let item = pools.ordered_items.get(scope as usize)?;
            (item.kind == SignatureKind::Type).then_some(item.declaration)
        }
        PathRow::Dot { parent, name, .. } => {
            let PathRow::Ident(unit) = pools.paths[parent as usize] else {
                return None;
            };
            if pools.identifiers[unit as usize].scope != UNIT_SCOPE {
                return None;
            }
            let declaration = *by_name.get(name as usize)?;
            (declaration != NONE).then_some(declaration)
        }
        PathRow::Apply { .. } => None,
    }
}

/// O(strings + items of the unit's signature): the `type_declarations` row
/// of each type item of the unit's own signature, indexed by its name's
/// string, NONE elsewhere. A later item of a name hides an earlier one, as
/// in the export table. Empty for a segment with no signature.
fn own_types(segment: &Segment) -> Vec<u32> {
    let pools = &segment.signature;
    let Some(&items) = pools.signatures.first() else {
        return Vec::new();
    };
    let mut by_name = vec![NONE; pools.strings.len()];
    for item in &pools.ordered_items[items.start as usize..(items.start + items.len) as usize] {
        if item.kind == SignatureKind::Type {
            by_name[pools.identifiers[item.ident as usize].name as usize] = item.declaration;
        }
    }
    by_name
}

/// The memo of nullary constructors: one row per type index.
/// `find_repr` reads `node` (compiler/ml/ctype.ml:720), `find_expans` reads
/// `expansion` and, for a private lookup that finds no public one,
/// `private_expansion` (compiler/ml/btype.ml:612). A row is live when its
/// `generation` is [`Memo::generation`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct SimpleMemo {
    /// The constructor node whose public expansion is memorized, or `NONE`.
    pub node: Ty,
    pub expansion: Ty,
    pub private_expansion: Ty,
    pub generation: u32,
}

/// One memo reference of a constructor with arguments that an expansion
/// reads through: OCaml's `abbrev_memo ref` (compiler/ml/types.ml), reduced
/// to the one entry slot 0 holds and the reference its list continues with
/// (`Mlink`, compiler/ml/ctype.ml:793-799). 16 bytes.
///
/// The reference is named by the index of the node's slot 0 in the list
/// pool, not by the node: a node of a type written through a module alias
/// and the node it expands to share one list, as they share `abbrev` in
/// OCaml (`newty2 level (Tconstr (path', args, abbrev))`, ctype.ml:1214),
/// and so share one row; and a node that was linked no longer holds its
/// list, while its entry still stands (`Mcons` keeps the path and the
/// node).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ChainRow {
    /// The node whose expansion slot 0 memorizes (`ty0` of `Mcons`,
    /// compiler/ml/btype.ml:629), or `NONE` for a reference no flagged
    /// expansion has written: a copy that only continues a chain.
    pub node: Ty,
    /// The type index of that node when it was expanded (the path of
    /// `Mcons`), with [`ENTRY_PRIVATE`] for a private expansion; `NONE`
    /// beside a `NONE` node.
    pub type_index: u32,
    /// What the list continues with, or `NONE`: the row of the node whose
    /// expansion made this one, or that node with `OWN_LINK` when it has no
    /// arguments (made while GADT instances are traced).
    pub parent: u32,
    /// The index of slot 0 in the list pool. The entry is live while that
    /// slot holds a node: `forget_abbrev` and a cleanup empty the slot.
    pub slot: u32,
}

/// Bit 31 of [`ChainRow::type_index`]: the entry is a private expansion
/// (`Mcons (Private, ..)`), which `find_repr` never returns
/// (compiler/ml/ctype.ml:722) and a public lookup does not see
/// (`lte_public`, compiler/ml/btype.ml:606-610).
pub const ENTRY_PRIVATE: u32 = 1 << 31;

/// Bit 31 of a `parent` ([`ChainRow::parent`], [`OwnMemo::parent`]): the
/// other bits are a node without arguments, whose memo is its row of
/// [`Memo::own`]; without it they are a row of [`Chains`]. `Mlink` of OCaml
/// holds a reference, whichever node it is of (compiler/ml/ctype.ml:793-799).
/// A node's handle has 30 bits, so none is `NONE`.
const OWN_LINK: u32 = 1 << 31;

/// The inherited memo entries (slice R3m; CHECKER_REWRITE 8.6, decisions
/// 16, 19 and 26): a pool of [`ChainRow`]s and the dense table that finds a
/// row from a constructor's slot 0. Empty, with no allocation, until the
/// first expansion of an [`INHERITS`] type.
///
/// Memory: `16 * rows.len() + 4 * by_slot.len()` bytes, and 4 a
/// type up to the last that was entered; `by_slot` reaches to the highest
/// slot 0 that has a row. A row is made for the node of each expansion of an
/// `INHERITS` type that has none, and for
/// each constructor with arguments of an expandable type that such an
/// expansion copies and does not link. Rows live until the worker resets
/// the checker for the next unit: a cleanup empties entries and cuts
/// `parent`s, and frees nothing, because a copy keeps naming the reference
/// of the node that made it (`Mlink` holds the reference, not its
/// content).
#[derive(Default)]
pub struct Chains {
    pub rows: Vec<ChainRow>,
    /// Indexed by a slot-0 list index: the row of that reference, or
    /// `NONE`. Shorter than the list pool: an index past its end has no row.
    pub by_slot: Vec<u32>,
    /// By type index, [`Chains::epoch`] when a node of the type last became
    /// an entry of a chain, of either kind. A walk for a type without one is
    /// not made: n expansions inside each other, each of another type, would
    /// walk n rows each. Shorter than the types: one beyond has none.
    entered: Vec<u32>,
    /// Advanced by each [`Checker::cleanup_abbrev`] that finds a type entered,
    /// and when the unit is forgotten.
    epoch: u32,
}

impl Chains {
    /// Amortized O(1): a node of the type became an entry.
    fn enter(&mut self, type_index: u32) {
        let index = type_index as usize;
        if index >= self.entered.len() {
            self.entered.resize(index + 1, 0);
        }
        self.entered[index] = self.epoch + 1;
    }

    /// O(1): whether a chain can have a live entry of the type.
    fn has(&self, type_index: u32) -> bool {
        self.entered.get(type_index as usize) == Some(&(self.epoch + 1))
    }

    /// O(1): no entry is live.
    fn forget(&mut self) {
        self.epoch = self.epoch.checked_add(1).expect("chain epoch exhausted");
    }

    /// Amortized O(1): a row with no entry for the reference at list index
    /// `slot`, continuing with row `parent`; `by_slot` grows to `slot + 1`.
    fn push(&mut self, slot: u32, parent: u32) -> u32 {
        let row = self.rows.len() as u32;
        self.rows.push(ChainRow {
            node: Ty(NONE),
            type_index: NONE,
            parent,
            slot,
        });
        if self.by_slot.len() <= slot as usize {
            self.by_slot.resize(slot as usize + 1, NONE);
        }
        self.by_slot[slot as usize] = row;
        row
    }
}

/// Both memos' bookkeeping. `cleanup_abbrev` is O(1) for the nullary memo
/// (a generation) and O(slots written since the last cleanup) for slot 0.
pub struct Memo {
    pub simple: Vec<SimpleMemo>,
    pub generation: u32,
    /// Live rows of `simple`: when 0, an instance or a copy makes no memo
    /// lookup at all ([`Checker::instance`]).
    pub live: u32,
    /// Constructor nodes whose slot 0 was written since the last cleanup
    /// (`Btype.memo`, compiler/ml/btype.ml:621), each held as the index of
    /// that slot 0 in the list pool: a node linked since then no longer
    /// holds its list, and a restore can bring the old descriptor back.
    pub memorized: Vec<Ty>,
    /// The inherited entries of constructors with arguments (R3m).
    pub chains: Chains,
    /// The scope of the last expansion (`previous_env`,
    /// compiler/ml/ctype.ml:1163).
    pub env: u32,
    /// The scope of the next one ([`Checker::set_env`]).
    pub next_env: u32,
    /// The memo of a constructor WITHOUT arguments that was expanded
    /// while GADT instances were traced, indexed by the node's handle
    /// (`proper_abbrevs` gives it the node's own `abbrev` then,
    /// compiler/ml/ctype.ml:200-202). Empty, with no allocation, until
    /// the first such expansion; grown to the node. (R3s;
    /// CHECKER_REWRITE 8.11, decision 100)
    pub own: Vec<OwnMemo>,
    /// The generation of `own`: advanced by [`Checker::cleanup_abbrev`]
    /// only (a generalization forgets `simple` and not a node's own
    /// memo), by 2, so that bit 0 of a row is free.
    pub own_generation: u32,
    /// Live rows of `own`: when 0, no site reads the table.
    pub own_live: u32,
}

/// One row of [`Memo::own`]: the `abbrev` reference of a constructor
/// node without arguments, as far as tracing uses it
/// (`abbrev_memo ref`, compiler/ml/types.ml: `Mnil`, `Mcons` or
/// `Mlink`). 16 bytes; the table grows to the graph's length at the
/// first constructor without arguments that is expanded under tracing
/// or copied by such an expansion, and with the graph after.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct OwnMemo {
    /// [`Memo::own_generation`] when `expansion` is live, with bit 0 set
    /// for a private expansion (`Mcons (Private, ..)`).
    pub generation: u32,
    /// What the node expanded to, or `NONE` for a node that was never
    /// memorized (`Mlink`) or whose entry was forgotten.
    pub expansion: Ty,
    /// The memo of the node whose traced expansion copied this one (`Mlink
    /// !abbreviations`, compiler/ml/ctype.ml:793-799), as
    /// [`ChainRow::parent`], or `NONE`. A row whose `expansion` is of an
    /// older generation has none (`abbr := Mnil`, compiler/ml/btype.ml:626).
    pub parent: u32,
    /// The type index the node had when the row was written (the path
    /// of `Mcons`): a node that was linked since no longer holds it.
    pub type_index: u32,
}

/// A row of [`Memo::own`] that holds nothing.
const NO_OWN: OwnMemo = OwnMemo {
    generation: 0,
    expansion: Ty(NONE),
    parent: NONE,
    type_index: NONE,
};

impl Default for Memo {
    /// O(1), allocates nothing.
    fn default() -> Self {
        Memo {
            simple: Vec::new(),
            generation: 1,
            live: 0,
            memorized: Vec::new(),
            chains: Chains::default(),
            env: super::graph::NONE,
            next_env: super::graph::NONE,
            own: Vec::new(),
            own_generation: 2,
            own_live: 0,
        }
    }
}

impl Memo {
    /// Forget the unit (`Checker::reset`): no entry of either memo is live
    /// and no slot is registered. O(1) a pool; `simple` keeps its rows,
    /// which a new generation empties, and so is never filled whole. The
    /// list slots are not written: the pool they were in is empty. (R5a-3)
    pub(super) fn reset(&mut self) {
        let Memo {
            simple: _,
            generation,
            live,
            memorized,
            chains,
            env,
            next_env,
            own,
            own_generation: _,
            own_live,
        } = self;
        *generation = generation
            .checked_add(1)
            .expect("memo generation exhausted");
        *live = 0;
        memorized.clear();
        chains.rows.clear();
        chains.by_slot.clear();
        chains.forget();
        *env = NONE;
        *next_env = NONE;
        own.clear();
        *own_live = 0;
    }
}

/// Which abbreviations a head expansion goes through.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ExpandMode {
    /// `expand_head_unif` (compiler/ml/ctype.ml:1279): public; a clash while
    /// binding the parameters is the caller's clash.
    Unif,
    /// `expand_head` (compiler/ml/ctype.ml:1283): public; a clash while
    /// binding the parameters stops the expansion and is undone.
    Safe,
    /// `expand_head_opt` (compiler/ml/ctype.ml:1323): private ones too.
    Opt,
    /// `expand_head_rigid` (compiler/ml/ctype.ml:3180-3185): `expand_head`
    /// with `rigid_variants` set for the call, so public abbreviations
    /// only, a clash of a step stops the expansion there, and the chain
    /// of GADT instances is added as in `Safe`. Read by `eqtype` (R3i).
    /// (Corrected in the tenth skeleton turn: it expanded private
    /// abbreviations since R3b; CHECKER_REWRITE 8.6, decision 113.)
    Rigid,
}

/// How many expansions a head expansion takes in its own loop before it
/// goes on in `Checker::expand_long`, which looks for a chain that comes
/// back to itself. It bounds nothing: a chain of any length is followed to
/// its end. (R5a-3)
const LONG_CHAIN: u32 = 32;

/// Bit 31 of the `extra` of a [`FrameKind::Expanding`] frame: the left head is
/// there, and the node named is on the way to the right one.
pub(super) const RIGHT: u32 = 1 << 31;

/// O(1): what a reference of a template is in its instance at `base`.
#[inline(always)]
fn relocate(reference: Ty, base: u32) -> Ty {
    if reference.0 & RELATIVE != 0 {
        Ty(base + (reference.0 & !RELATIVE))
    } else {
        reference
    }
}

/// How far [`Checker::bind_parameters`] is.
#[derive(Default)]
pub(super) struct Bound {
    next: u32,
    /// The arguments do not have the structure of the parameters.
    unfit: bool,
    /// One was unified, which says nothing of a type that holds itself.
    unified: bool,
    /// Nothing in the arguments can hold the type.
    acyclic: bool,
    speculation: Option<(super::graph::Speculation, usize)>,
}

/// `Frame::extra` of an entry of [`Checker::lower_scoped`]'s walk whose
/// node is a variant met as the `more` of another: walked in line.
const IN_LINE: u32 = 1;

impl Checker {
    /// O(1), one store: the environment of the expansions from here on. Nothing is
    /// forgotten yet: a copy links to what the memo has (compiler/ml/ctype.ml:779) until
    /// something is expanded. (R3b)
    #[inline]
    pub fn set_env(&mut self, env: u32) {
        self.memo.next_env = env;
    }

    /// `check_abbrev_env` (compiler/ml/ctype.ml:1163), the first step of every expansion
    /// of a constructor, also of one that does not expand (1188). One compare, and one
    /// [`Checker::cleanup_abbrev`] when the last one was in another environment. (R5b-6)
    #[inline(always)]
    pub(super) fn check_env(&mut self) {
        if self.memo.next_env != self.memo.env {
            self.change_env();
        }
    }

    /// [`Checker::check_env`] for the heads of two types, which asks nothing when
    /// neither is a constructor. One compare in the same environment.
    #[inline(always)]
    pub(super) fn check_env_of(&mut self, left: Ty, right: Ty) {
        if self.memo.next_env != self.memo.env {
            self.change_env_of(left, right);
        }
    }

    #[cold]
    #[inline(never)]
    fn change_env_of(&mut self, left: Ty, right: Ty) {
        for ty in [left, right] {
            let ty = self.g.repr(ty);
            if self.g.nodes[ty.0 as usize].tag() == CONSTR {
                return self.change_env();
            }
        }
    }

    /// [`Checker::check_env`] in another environment than before.
    #[cold]
    #[inline(never)]
    fn change_env(&mut self) {
        self.cleanup_abbrev();
        self.memo.env = self.memo.next_env;
    }

    /// O(slot-0 memos written since the last cleanup): clear each, drop the
    /// list, and advance the nullary memo's generation (one store).
    /// `Btype.cleanup_abbrev`, compiler/ml/btype.ml:623. Not logged in the
    /// trail: a restore runs a cleanup (compiler/ml/btype.ml:779). (R3b)
    /// While [`Chains`] has a row, each cleaned slot also ends the chain at
    /// its row ([`Checker::cut_chain`]: one table load more a slot); with no
    /// row the loop is as it was. (R3m)
    pub fn cleanup_abbrev(&mut self) {
        let chained = !self.memo.chains.rows.is_empty();
        for index in 0..self.memo.memorized.len() {
            #[cfg(test)]
            super::steps::tick();
            let slot = self.memo.memorized[index];
            self.g.lists[slot.0 as usize] = Ty(NONE);
            if chained {
                self.cut_chain(slot.0);
            }
        }
        self.memo.memorized.clear();
        if !self.memo.chains.entered.is_empty() {
            self.memo.chains.forget();
        }
        self.memo.generation = self
            .memo
            .generation
            .checked_add(1)
            .expect("memo generation exhausted");
        self.memo.live = 0;
        // The own memos of nullary constructors (R3s): one load and one
        // untaken branch when none is live.
        if self.memo.own_live != 0 {
            self.forget_own_memos();
        }
    }

    /// O(1): every row of `Memo::own` is dead: a new generation.
    /// `cleanup_abbrev` empties each registered `abbrev`
    /// (compiler/ml/btype.ml:623-627), a nullary node's own one
    /// included. (R3s)
    #[cold]
    fn forget_own_memos(&mut self) {
        self.memo.own_generation = self
            .memo
            .own_generation
            .checked_add(2)
            .expect("memo generation exhausted");
        self.memo.own_live = 0;
    }

    /// O(1): the expansion constructor node `ty` (no arguments) has in
    /// its own memo, of either kind, or `NONE`: one row load.
    /// `find_expans Private p !memo` on the node's own `abbrev`
    /// (compiler/ml/btype.ml:612-619). (R3s; decision 100)
    pub(super) fn own_expansion(&self, ty: Ty) -> Ty {
        match self.memo.own.get(ty.0 as usize) {
            Some(row) if row.generation & !1 == self.memo.own_generation => row.expansion,
            _ => Ty(NONE),
        }
    }

    /// [`Checker::find_expansion`] for constructor node `ty` WITHOUT
    /// arguments whose row of `Memo::simple` holds nothing, when
    /// `Memo::own_live` is not 0: while GADT instances are traced, the
    /// node's own memo, a private entry only for a private lookup
    /// (`lookup_abbrev = proper_abbrevs path args abbrev`,
    /// compiler/ml/ctype.ml:1191-1192, 200-202); otherwise `NONE` (the
    /// own memo of a node is not read outside tracing). One load of
    /// `Checker::gadt` and one row load. (R3s)
    #[cold]
    #[inline(never)]
    fn find_own_expansion(&self, ty: Ty, private: bool) -> Ty {
        if self.gadt & super::unify::GADT_TRACING == 0 {
            return Ty(NONE);
        }
        let generation = self.memo.own_generation;
        match self.memo.own.get(ty.0 as usize) {
            Some(row)
                if row.generation == generation
                    || (private && row.generation == generation | 1) =>
            {
                row.expansion
            }
            _ => Ty(NONE),
        }
    }

    /// [`Checker::memorize`] for constructor node `ty` WITHOUT arguments
    /// while GADT instances are traced: the row of `Memo::own` at the
    /// node's handle (the table grows to it, amortized), in place of the
    /// row of `Memo::simple` (`proper_abbrevs`, compiler/ml/ctype.ml:
    /// 200-202). Not logged, as slot 0 is not. (R3s)
    #[cold]
    #[inline(never)]
    fn memorize_own(&mut self, ty: Ty, expansion: Ty, private: bool) {
        let index = ty.0 as usize;
        if index >= self.memo.own.len() {
            self.memo.own.resize(self.g.nodes.len(), NO_OWN);
        }
        let type_index = self.g.nodes[index].a;
        let generation = self.memo.own_generation;
        self.memo.chains.enter(type_index);
        let row = &mut self.memo.own[index];
        if row.expansion.0 == NONE || row.generation & !1 != generation {
            self.memo.own_live += 1;
            // An entry a cleanup emptied took its continuation with it
            // (`abbr := Mnil`, compiler/ml/btype.ml:626); a row that was
            // never memorized keeps the node it continues with (`Mlink`).
            if row.expansion.0 != NONE {
                row.parent = NONE;
            }
        }
        *row = OwnMemo {
            generation: generation | u32::from(private),
            expansion,
            type_index,
            ..*row
        };
    }

    /// `find_repr p !abbrevs` (compiler/ml/ctype.ml:720-724, 778-782) for
    /// a constructor of type `type_index` that an expansion has just copied:
    /// from `link`, the memo of the node expanded, through the parents, the
    /// node of the first live public entry of that type; `NONE` at the end.
    /// A row of [`Memo::own`] whose entry is of an older generation ends the
    /// chain (`Mnil`; a cleanup cuts the rows of [`Chains`] itself); a row
    /// that was never memorized is passed (`Mlink`). O(1) for a type without
    /// an entry ([`Chains::has`]); else one step a row: at most the number of
    /// expansions above this copy that did not link. (R3m, R3s; decision 109)
    fn ancestor(&self, mut link: u32, type_index: u32) -> Ty {
        if !self.memo.chains.has(type_index) {
            return Ty(NONE);
        }
        while link != NONE {
            #[cfg(test)]
            super::steps::tick();
            if link & OWN_LINK != 0 {
                let at = Ty(link & !OWN_LINK);
                let Some(&row) = self.memo.own.get(at.0 as usize) else {
                    break;
                };
                if row.expansion.0 != NONE {
                    if row.generation & !1 != self.memo.own_generation {
                        break;
                    }
                    if row.generation & 1 == 0 && row.type_index == type_index {
                        return at;
                    }
                }
                link = row.parent;
            } else {
                // A private entry carries `ENTRY_PRIVATE` and equals no type.
                let row = self.memo.chains.rows[link as usize];
                if row.type_index == type_index && self.g.lists[row.slot as usize].0 != NONE {
                    return row.node;
                }
                link = row.parent;
            }
        }
        Ty(NONE)
    }

    /// The pass of a traced expansion of node `ty`, whose memo is `link`,
    /// over the nodes `made` that its instance has: each constructor without
    /// arguments whose type has [`ABBREV`], [`PRIVATE`], [`ALIAS`] or
    /// [`NEWTYPE`] (one `TypeInfo` load; any other type never expands)
    /// becomes a link to the node [`Checker::ancestor`] finds for its type
    /// (`Some ty when repr ty != t -> Tlink ty`, compiler/ml/ctype.ml:782),
    /// or gets a row of `Memo::own` that continues with `link` (`Mlink
    /// !abbreviations`, 796-798). It is what `Checker::link_memorized` does
    /// through `Memo::simple` when nothing is traced; without it a type that
    /// reaches itself is unfolded without end. A constructor with arguments
    /// goes to [`Checker::inherit`] when `ty` has none: `link_memorized` had
    /// no chain for it. One step a node, plus the chain. (R3s; decision 109)
    fn inherit_own(&mut self, link: u32, made: std::ops::Range<usize>) {
        for index in made {
            #[cfg(test)]
            super::steps::tick();
            let node = self.g.nodes[index];
            if node.tag() != CONSTR {
                continue;
            }
            if node.arity() != 0 {
                if link & OWN_LINK != 0 {
                    self.inherit(Ty(index as u32), node, link);
                }
                continue;
            }
            if self.types.info(node.a).flags & (ABBREV | PRIVATE | ALIAS | NEWTYPE) == 0 {
                continue;
            }
            let target = self.ancestor(link, node.a);
            if target.0 != NONE {
                self.g.nodes[index] = link_node(node, target);
                continue;
            }
            if index >= self.memo.own.len() {
                self.memo.own.resize(self.g.nodes.len(), NO_OWN);
            }
            // A constrained parameter was unified with a part of the instance:
            // an entry the node has by now is in front of the link.
            let row = &mut self.memo.own[index];
            row.parent = link;
            if row.expansion.0 == NONE {
                row.type_index = node.a;
            }
        }
    }

    /// O(1): forget the nullary memo and nothing else: no slot-0 memo is
    /// touched and no row is read. `simple_abbrevs () := Mnil`, the first
    /// step of every generalization (compiler/ml/ctype.ml:519, 543, 668).
    /// The generation advances only when a row is live, so generalizations
    /// that follow no nullary expansion cost one load and one untaken
    /// branch and never exhaust the generation. Not logged in the trail, as
    /// the memo is not. (R3b)
    #[inline]
    pub fn forget_simple_memo(&mut self) {
        if self.memo.live != 0 {
            self.memo.generation = self
                .memo
                .generation
                .checked_add(1)
                .expect("memo generation exhausted");
            self.memo.live = 0;
        }
    }

    /// [`Checker::forget_simple_memo`], then `Graph::generalize`: its cost
    /// plus O(1). `generalize`, compiler/ml/ctype.ml:518-520. Every
    /// generalization of the checker goes through here; `Graph::generalize`
    /// alone is the kernel's walk and forgets nothing. (R3b)
    pub fn generalize(&mut self, root: Ty) {
        self.forget_simple_memo();
        self.g.generalize(root);
    }

    /// [`Checker::forget_simple_memo`], then `Graph::generalize_structure`:
    /// its cost plus O(1). `generalize_structure`,
    /// compiler/ml/ctype.ml:542-544. (R3b)
    pub fn generalize_structure(&mut self, root: Ty, var_level: u32) {
        self.forget_simple_memo();
        self.g.generalize_structure(root, var_level);
    }

    /// O(1): the memorized expansion of constructor node `ty` for a public
    /// (`private == false`) or private lookup, or `NONE`. One node load, then
    /// one list load (arguments) or one `simple` row load (nullary).
    /// `find_expans`, compiler/ml/btype.ml:612. (R3b)
    pub fn find_expansion(&self, ty: Ty, private: bool) -> Ty {
        let node = self.g.nodes[ty.0 as usize];
        if node.arity() == 0 {
            return match self.memo.simple.get(node.a as usize) {
                Some(row) if row.generation == self.memo.generation => {
                    // A private lookup takes the newest entry of either
                    // kind; a public one is newer than a private one, which
                    // is memorized only when no expansion was found.
                    if private && row.expansion.0 == NONE {
                        row.private_expansion
                    } else {
                        row.expansion
                    }
                }
                // While GADT instances are traced the expansion is in
                // the node's own memo, and `simple` is empty (turning
                // tracing on cleaned it): one load of `own_live`. (R3s)
                _ if self.memo.own_live != 0 => self.find_own_expansion(ty, private),
                _ => Ty(NONE),
            };
        }
        let slot = self.g.lists[node.b as usize];
        if private || node.head & MEMO_PRIVATE == 0 {
            slot
        } else {
            Ty(NONE)
        }
    }

    /// O(1): the node a copy of a nullary constructor of this type links to,
    /// or `NONE`: one `simple` row load and one compare. `find_repr`,
    /// compiler/ml/ctype.ml:720. (R3b)
    #[inline]
    pub fn find_repr(&self, type_index: u32) -> Ty {
        match self.memo.simple.get(type_index as usize) {
            Some(row) if row.generation == self.memo.generation => row.node,
            _ => Ty(NONE),
        }
    }

    /// Amortized O(1): record `expansion` for constructor node `ty` (slot 0
    /// and the head bit, or the `simple` row). `memorize_abbrev`,
    /// compiler/ml/btype.ml:629. (R3b)
    pub fn memorize(&mut self, ty: Ty, expansion: Ty, private: bool) {
        let node = self.g.nodes[ty.0 as usize];
        if node.arity() == 0 {
            // `proper_abbrevs` (ctype.ml:200-202): one load of `gadt`.
            if self.gadt & super::unify::GADT_TRACING != 0 {
                return self.memorize_own(ty, expansion, private);
            }
            let index = node.a as usize;
            if index >= self.memo.simple.len() {
                self.memo.simple.resize(index + 1, STALE);
            }
            let row = &mut self.memo.simple[index];
            if row.generation != self.memo.generation {
                *row = SimpleMemo {
                    generation: self.memo.generation,
                    ..STALE
                };
                self.memo.live += 1;
            }
            if private {
                row.private_expansion = expansion;
            } else {
                row.node = ty;
                row.expansion = expansion;
            }
            return;
        }
        // Slot 0 and the head bit are not logged: a restore runs a cleanup
        // (compiler/ml/btype.ml:779), and the bit is read only beside a slot.
        self.g.lists[node.b as usize] = expansion;
        let head = if private {
            node.head | MEMO_PRIVATE
        } else {
            node.head & !MEMO_PRIVATE
        };
        self.g.nodes[ty.0 as usize].head = head;
        self.memo.memorized.push(Ty(node.b));
    }

    /// O(1): drop the memorized expansion of constructor node `ty`.
    /// `forget_abbrev`, compiler/ml/btype.ml:646. (R3b; called by R3c)
    pub fn forget_abbrev(&mut self, ty: Ty) {
        let node = self.g.nodes[ty.0 as usize];
        if node.arity() != 0 {
            self.g.lists[node.b as usize] = Ty(NONE);
            return;
        }
        if let Some(row) = self.memo.simple.get_mut(node.a as usize)
            && row.generation == self.memo.generation
        {
            *row = STALE;
            self.memo.live -= 1;
        }
        // The node's own memo (R3s): one load when none is live.
        if self.memo.own_live != 0
            && let Some(row) = self.memo.own.get_mut(ty.0 as usize)
            && row.expansion.0 != NONE
            && row.generation & !1 == self.memo.own_generation
        {
            // `mem := rem` (compiler/ml/btype.ml:646-650): the entry
            // goes, what it continued with stays.
            row.expansion = Ty(NONE);
            self.memo.own_live -= 1;
        }
    }

    /// One step of expansion of constructor node `ty` (a representative).
    /// `Ok(NONE)` when it does not expand (`Cannot_expand`). A memo hit is
    /// O(1) plus one [`Checker::lower`] of the expansion to the node's level
    /// (one step when it is already there). A miss is one instance of the
    /// manifest's template at the node's level (O(template)), one link per
    /// parameter, and one `memorize`, written before the body is made
    /// (`subst`, compiler/ml/ctype.ml:1113). An [`ALIAS`] row makes one
    /// constructor node of the target type sharing the argument list.
    /// `expand_abbrev_gen`, compiler/ml/ctype.ml:1187. (R3b)
    pub fn expand_once(&mut self, ty: Ty, mode: ExpandMode) -> Result<Ty, Clash> {
        let node = self.g.nodes[ty.0 as usize];
        if node.tag() != CONSTR {
            return Ok(Ty(NONE));
        }
        self.check_env();
        let private = mode == ExpandMode::Opt;
        let mut memorized = self.find_expansion(ty, private);
        let mut info = ABSTRACT;
        if memorized.0 == NONE {
            info = self.types.info(node.a);
            // `find_expans` goes on through `Mlink` (btype.ml:618): the
            // entries of the nodes whose expansions made this one.
            if info.flags & INHERITS != 0 && node.arity() != 0 {
                memorized = self.inherited_expansion(node, private);
            }
        }
        if memorized.0 != NONE {
            // `update_level env level ty'` unless the node is generic; a
            // clash is ignored (compiler/ml/ctype.ml:1196-1201). The test
            // of the level is update_level's own first one (ctype.ml:586).
            // The ignored `Unify` takes its trace with it: the escaping pair
            // of the explaining mode is dropped.
            let expansion = self.g.repr(memorized);
            if node.level != GENERIC && self.g.nodes[expansion.0 as usize].level > node.level {
                let trace = self.trace.len();
                if self.lower(expansion, node.level).is_err() {
                    self.trace.truncate(trace);
                }
            }
            return Ok(self.g.repr(expansion));
        }
        if node.head & CLASHES != 0 {
            return if mode == ExpandMode::Safe {
                Ok(Ty(NONE))
            } else {
                Err(Clash)
            };
        }
        if info.flags & ALIAS != 0 {
            return Ok(self.expand_alias(ty, node, info.manifest));
        }
        let expands = info.flags & ABBREV != 0 || (private && info.flags & PRIVATE != 0);
        if !expands {
            return Ok(Ty(NONE));
        }
        // `subst` raises `Unify []` on an arity mismatch (ctype.ml:1110).
        if u32::from(info.arity) != node.arity() {
            return Err(Clash);
        }
        self.subst(ty, node, info, mode)
    }

    /// O(1): the expansion of a path through a module alias, a constructor
    /// node of the target type at the node's level sharing its list (and
    /// with it the memo of a constructor with arguments, as OCaml's
    /// `newty2 level (Tconstr (path', args, abbrev))` shares `abbrev`,
    /// compiler/ml/ctype.ml:1211-1214). The old checker memorizes a nullary
    /// one in the nullary memo (CHECKER_REWRITE 8.6, decision 2), so this
    /// does too; one with arguments is not memorized, as the old checker's
    /// rewrite of a parameterised alias is not (types/ctype.rs, `Rewrite`).
    fn expand_alias(&mut self, ty: Ty, node: Node, target: u32) -> Ty {
        let expansion = self.g.push(Node {
            head: node.head & !MEMO_PRIVATE,
            a: target,
            ..node
        });
        if node.arity() == 0 {
            self.memorize(ty, expansion, false);
        }
        expansion
    }

    /// `subst` (compiler/ml/ctype.ml:1100-1123) for constructor node `ty`
    /// with `manifest`: the memo is written first, naming the body the
    /// instance is about to make; then one instance of the manifest's
    /// template at the node's level, O(template); then each fresh parameter
    /// variable is linked to its argument and the argument lowered to the
    /// node's level (`unify1_var`, ctype.ml:2216): O(arity) and one compare
    /// each. A parameter that is not a fresh variable (a constrained
    /// declaration) is unified with [`Checker::unify`], or for a type with
    /// [`PROJECTS`] all of them are read by `Checker::project`, which gives
    /// a parameter linked before it the same argument; in every mode but
    /// `Unif` that runs under a speculation opened at that parameter, and a
    /// clash restores it: `Safe` then does not expand (`try_expand_safe`,
    /// ctype.ml:1251) and `Opt` returns the clash to [`Checker::expand_head`].
    /// A clash it swallows itself (`Safe`) takes its trace with it:
    /// [`Checker::trace`] is cut back to its length when the speculation
    /// was opened (CHECKER_REWRITE 8.6, decision 25); the clash `Opt`
    /// returns is cut by [`Checker::expand_head`].
    /// For an [`INHERITS`] type the entry is also written to the node's row
    /// of [`Chains`] ([`Checker::chain_entry`], O(1)) and the pass over the
    /// instance's nodes gives each copied constructor with arguments its
    /// place in the chain ([`Checker::link_memorized`]); `info` is the row
    /// [`Checker::expand_once`] loaded. (R3m)
    ///
    /// An equation (R3h; CHECKER_REWRITE 8.9, decision 67, step 4) gets
    /// one arm at the top, taken when `info.flags` has [`NEWTYPE`]: the
    /// body of its manifest is a node of the graph, so the entry is
    /// memorized with the handle the copy is about to get (the next
    /// node) and then the body is copied at the node's level with
    /// [`Checker::copy`]. No row has both [`NEWTYPE`] and a manifest
    /// until `add_gadt_equation` writes one. O(nodes of the
    /// body), the cost of [`Checker::copy`].
    ///
    /// GADT instances (R3s; CHECKER_REWRITE 8.11): one load of
    /// `Checker::gadt` and one branch; while they are traced the call
    /// is [`Checker::subst_traced`].
    fn subst(&mut self, ty: Ty, node: Node, info: TypeInfo, mode: ExpandMode) -> Result<Ty, Clash> {
        if self.gadt & super::unify::GADT_TRACING != 0 {
            return self.subst_traced(ty, node, info, mode);
        }
        self.subst_plain(ty, node, info, mode)
    }

    /// An expansion that was not memorized, while GADT instances are
    /// traced (compiler/ml/ctype.ml:1215-1227). `lv` is the higher of
    /// the expansion level of an equation (the `Newtype` row of a type
    /// with [`NEWTYPE`] and a manifest: `find_type_expansion`'s third
    /// component) and [`Checker::instance_level`] of `ty` (read behind
    /// `GADT_MEMBER`); 0 with neither.
    ///
    /// - The node is not below `lv`: `subst_plain`; then
    ///   [`Checker::inherit_own`] over the nodes of the instance; then, when `lv` is not 0, `ty` and the
    ///   expansion join the set of `lv` ([`Checker::add_instances`]).
    /// - The node is below `lv` (`if level < lv then raise (Unify [(ty,
    ///   newvar2 level)])`): in [`ExpandMode::Unif`] `subst_plain` runs
    ///   first, as OCaml's `subst` has run when the test is made (the
    ///   memo it wrote stays), and the clash is
    ///   [`Checker::instance_clash`]; in the other modes OCaml's handler
    ///   backtracks to before the expansion (`try_expand_safe`, ctype.ml:
    ///   1259-1264; `expand_head_opt`, 1323-1329), which leaves nothing
    ///   but a cleanup of the memos: [`Checker::cleanup_abbrev`], then
    ///   `Ok(NONE)` in `Safe` and the clash otherwise, with no node made.
    ///
    /// Cold. O(1) plus the callees. (R3s; decisions 99 and 108)
    #[cold]
    #[inline(never)]
    fn subst_traced(&mut self, ty: Ty, node: Node, info: TypeInfo, mode: ExpandMode) -> Result<Ty, Clash> {
        let mut lv = 0;
        if info.flags & NEWTYPE != 0 {
            lv = self.types.newtypes[info.newtype as usize].expansion_level;
        }
        if self.gadt & super::unify::GADT_MEMBER != 0 {
            lv = lv.max(self.instance_level(ty));
        }
        let refused = node.level < lv;
        if refused && mode != ExpandMode::Unif {
            self.cleanup_abbrev();
            return if mode == ExpandMode::Safe {
                Ok(Ty(NONE))
            } else {
                Err(Clash)
            };
        }
        let first = self.g.nodes.len();
        let expansion = self.subst_plain(ty, node, info, mode)?;
        // Before the refusal: the memo of a refused expansion stays, and the
        // nodes of its body continue with it (ctype.ml:1221, 1226).
        if expansion.0 != NONE {
            let (link, end) = if node.arity() == 0 {
                (ty.0 | OWN_LINK, self.g.nodes.len())
            } else {
                // `subst_plain` makes the row only for an `INHERITS` type.
                let entry = if mode == ExpandMode::Opt {
                    node.a | ENTRY_PRIVATE
                } else {
                    node.a
                };
                let made = self.types.manifests[info.manifest as usize]
                    .template
                    .node_len;
                (
                    self.chain_entry(node.b, ty, entry),
                    self.g.nodes.len().min(first + made as usize),
                )
            };
            self.inherit_own(link, first..end);
        }
        if refused {
            return Err(self.instance_clash(ty, node.level));
        }
        if expansion.0 == NONE {
            return Ok(expansion);
        }
        let expansion = self.g.repr(expansion);
        if lv != 0 {
            self.add_instances(lv, &[ty, expansion]);
        }
        Ok(expansion)
    }

    /// `raise (Unify [(ty, newvar2 level)])` of an expansion below its
    /// set's level (compiler/ml/ctype.ml:1226): in `Mode::Explain` the
    /// pair of `ty` and a new variable at `level` goes on
    /// [`Checker::trace`], the pair [`Checker::lower`] reports for a
    /// member it may not lower (ctype.ml:589). No text: the printer
    /// tells it from an escaping constructor by the pair
    /// (compiler/ml/printtyp.ml:1342-1359). O(1) amortized. (R3s;
    /// decision 102)
    #[cold]
    fn instance_clash(&mut self, ty: Ty, level: u32) -> Clash {
        if self.g.mode == super::graph::Mode::Explain {
            let var = self.g.push(Node {
                head: VAR,
                level,
                a: NONE,
                b: 0,
            });
            self.trace.push([ty, var]);
        }
        Clash
    }

    /// The stub `body0` of OCaml's `subst` (compiler/ml/ctype.ml:1118-1129),
    /// a variable that is memorized as the expansion and then unified with
    /// the body, for an expansion whose `body` is a node of the unit with
    /// children (the abbreviations of an open group in step 10,
    /// `Decls::close_stubs`): the occurrence test of that unification meets
    /// the variable when an expansion under way leads back to itself
    /// through a structure. `NONE` for any other body: an instance is new
    /// and a variable or a childless node holds nothing. O(1); the test is
    /// one [`Checker::occur`] over the body, what an instance of it would
    /// cost. (R5a-3; CHECKER_REWRITE 10.13, decision 31)
    #[cold]
    #[inline(never)]
    fn stand_in(&mut self, body: Ty, level: u32) -> Ty {
        if body.0 & RELATIVE != 0 {
            return Ty(NONE);
        }
        let body = self.g.repr(body);
        let node = self.g.nodes[body.0 as usize];
        if node.tag() == VAR || super::unify::childless(node) {
            return Ty(NONE);
        }
        let serial = self.g.nodes.len() as u32;
        self.g.push(Node {
            head: VAR,
            level,
            a: NONE,
            b: serial,
        })
    }

    /// The body of [`Checker::subst`], whose text describes it. Always
    /// inline: it has two call sites, the one every expansion runs and
    /// one in the cold [`Checker::subst_traced`]; out of line the first
    /// costs 40 instructions an expansion (measured; decision 111).
    #[inline(always)]
    fn subst_plain(&mut self, ty: Ty, node: Node, info: TypeInfo, mode: ExpandMode) -> Result<Ty, Clash> {
        let manifest = self.types.manifests[info.manifest as usize];
        if info.flags & NEWTYPE != 0 {
            // `memorize_abbrev` before the copy of the body (ctype.ml:1124):
            // a node of the type itself in the body links to `ty`.
            let body = Ty(self.g.nodes.len() as u32);
            self.memorize(ty, body, mode == ExpandMode::Opt);
            let level = std::mem::replace(&mut self.g.level, node.level);
            let copy = self.copy(manifest.body);
            self.g.level = level;
            debug_assert_eq!(copy, body, "the body of an equation is generic");
            return Ok(self.g.repr(copy));
        }
        let (body, base, acyclic) = self.begin_subst(ty, node, info, mode)?;
        let mut bound = Bound {
            acyclic,
            ..Bound::default()
        };
        let result = loop {
            match self.bind_parameters(ty, node, base, mode, &mut bound) {
                Ok(Some([param, argument])) => {
                    if self.unify(&mut Declines, param, argument).is_err() {
                        break Err(Clash);
                    }
                }
                Ok(None) => break Ok(()),
                Err(Clash) => break Err(Clash),
            }
        };
        match (result, bound.speculation) {
            (Ok(()), Some((token, _))) => self.g.keep(token),
            (Err(Clash), Some((token, trace))) => {
                self.restore(token);
                self.trace.truncate(trace);
                return if mode == ExpandMode::Safe {
                    Ok(Ty(NONE))
                } else {
                    Err(Clash)
                };
            }
            (Ok(()), None) => {}
            (Err(Clash), None) => return Err(Clash),
        }
        let body = self.g.repr(body);
        if self.types.open_group && !bound.unified {
            self.types.acyclic = [body.0, self.g.nodes.len() as u32];
        }
        Ok(body)
    }

    /// The first half of [`Checker::subst_plain`], before the parameters: the
    /// memo written, and one instance of the manifest. Its body, the first
    /// node it made, and whether nothing in the arguments of `ty` can hold
    /// `ty`. O(template).
    #[inline(always)]
    fn begin_subst(
        &mut self,
        ty: Ty,
        node: Node,
        info: TypeInfo,
        mode: ExpandMode,
    ) -> Result<(Ty, u32, bool), Clash> {
        let manifest = self.types.manifests[info.manifest as usize];
        let open = self.types.open_group;
        // An expansion of a type of which nothing holds itself: nothing in
        // its arguments does, and no node was made or linked since.
        let acyclic = open && self.types.acyclic == [ty.0, self.g.nodes.len() as u32];
        let stand_in = if open {
            self.stand_in(manifest.body, node.level)
        } else {
            Ty(NONE)
        };
        let base = self.g.nodes.len() as u32;
        let body = relocate(manifest.body, base);
        let private = mode == ExpandMode::Opt;
        self.memorize(
            ty,
            if stand_in.0 == NONE { body } else { stand_in },
            private,
        );
        // `abbreviations () := abbrev` (ctype.ml:1126): the copies below
        // read the list this node's reference now starts.
        let chain = if info.flags & INHERITS != 0 && node.arity() != 0 {
            let entry = if private { node.a | ENTRY_PRIVATE } else { node.a };
            self.chain_entry(node.b, ty, entry)
        } else {
            NONE
        };
        let level = self.g.level;
        self.g.level = node.level;
        let first = self.g.nodes.len();
        self.g.instance(manifest.template);
        let cells = info.flags & OPEN_ROW != 0;
        if self.memo.live != 0 || chain != NONE || cells {
            self.link_memorized(first, chain, cells);
        }
        self.g.level = level;
        if stand_in.0 != NONE {
            self.occur(stand_in, body)?;
            self.g.link(stand_in, body);
        }
        Ok((body, base, acyclic))
    }

    /// The parameters of the instance at `base` of the manifest of `ty`, whose
    /// descriptor is `node`, from the one `bound` is at: a new variable is
    /// linked to its argument, others are unified with theirs
    /// (compiler/ml/ctype.ml:1130). The answer is the next pair to unify,
    /// after which the caller comes again, or `None` at the end. 1 step a
    /// parameter; [`Checker::project`] or [`Checker::bind_fitting`] at the
    /// first that is no new variable, for a type with [`PROJECTS`].
    #[inline(always)]
    fn bind_parameters(
        &mut self,
        ty: Ty,
        node: Node,
        base: u32,
        mode: ExpandMode,
        bound: &mut Bound,
    ) -> Result<Option<[Ty; 2]>, Clash> {
        let open = self.types.open_group;
        let info = self.types.info(node.a);
        let params = self.types.manifests[info.manifest as usize].params;
        for index in bound.next..node.arity() {
            #[cfg(test)]
            super::steps::tick();
            let param = self
                .g
                .repr(relocate(self.types.roots[(params + index) as usize], base));
            let argument = self.g.repr(self.g.lists[(node.b + 1 + index) as usize]);
            let fresh = param.0 >= base && self.g.nodes[param.0 as usize].tag() == VAR;
            if fresh {
                // The occurrence test of `unify_var` (ctype.ml:2757) finds
                // nothing in a new variable; but in an open group it expands
                // a type that holds itself, which binds what that needs. Of
                // uses nested n deep only the outermost is walked. After an
                // earlier parameter was unified it is not new: that can have
                // put it into the argument (`'p = option<'q>`, used as
                // `s<'y, 'y>`).
                if bound.unified || (open && !bound.acyclic) {
                    self.occur(param, argument)?;
                }
                self.g.link(param, argument);
                if self.g.nodes[argument.0 as usize].level > node.level {
                    self.lower(argument, node.level)?;
                }
            } else {
                if mode != ExpandMode::Unif && bound.speculation.is_none() {
                    bound.speculation = Some((self.g.speculate(), self.trace.len()));
                }
                if info.reserved & PROJECTS != 0 {
                    if !open {
                        self.project(ty, base)?;
                        break;
                    }
                    // An argument can hold the variable of a stub, which the
                    // parameters bind (typedecl.ml:1588-1593): only what
                    // has their structure as it stands is not unified.
                    if !std::mem::replace(&mut bound.unfit, true) && self.bind_fitting(node, base) {
                        if !bound.acyclic {
                            // Not a parameter: those are the arguments now.
                            let new = super::decl::variable(&mut self.g);
                            for at in 0..node.arity() {
                                #[cfg(test)]
                                super::steps::tick();
                                let argument = self.g.lists[(node.b + 1 + at) as usize];
                                self.occur(new, argument)?;
                            }
                        }
                        break;
                    }
                }
                bound.unified = true;
                bound.next = index + 1;
                self.expansion_unified = true;
                return Ok(Some([param, argument]));
            }
        }
        Ok(None)
    }

    /// The first expansion on the way to the heads of the pair of `frame`
    /// ([`FrameKind::Expanding`]) that unifies a parameter with its argument:
    /// the frame goes back on the stack, and above it the parameters
    /// ([`FrameKind::Parameters`]), so that expansions that need each other n
    /// deep need no machine stack. `false` when both heads are there.
    ///
    /// The parameters of a type with [`PROJECTS`] are read by
    /// `Checker::project`, which needs no machine stack. 1 step an
    /// expansion; those before the one `frame` stopped at are not passed again.
    /// A chain that comes back to a node it has passed is a clash, as in
    /// `Checker::expand_long`.
    pub(super) fn expand_on_frames(&mut self, mut frame: Frame) -> Result<bool, Clash> {
        let mut head = self.g.repr(Ty(frame.extra & !RIGHT));
        let (mut remembered, mut distance, mut limit) = (head, 0u32, 1u32);
        loop {
            #[cfg(test)]
            super::steps::tick();
            let node = self.g.nodes[head.0 as usize];
            if self.binds_by_unifying(head, node) {
                let info = self.types.info(node.a);
                let (body, base, acyclic) = self.begin_subst(head, node, info, ExpandMode::Unif)?;
                let mut bound = Bound {
                    acyclic,
                    ..Bound::default()
                };
                if let Some(pair) =
                    self.bind_parameters(head, node, base, ExpandMode::Unif, &mut bound)?
                {
                    frame.extra = frame.extra & RIGHT | head.0;
                    self.frames.push(frame);
                    self.wait_for(pair, [head, Ty(base)], node, &bound);
                    return Ok(true);
                }
                if self.types.open_group {
                    self.types.acyclic = [self.g.repr(body).0, self.g.nodes.len() as u32];
                }
            }
            let next = self.expand_once(head, ExpandMode::Unif)?;
            let next = if next.0 == NONE {
                head
            } else {
                self.g.repr(next)
            };
            if next != head {
                head = next;
                if head == remembered {
                    return Err(Clash);
                }
                distance += 1;
                if distance == limit {
                    (remembered, distance, limit) = (head, 0, limit.saturating_mul(2));
                }
            } else if frame.extra & RIGHT == 0 {
                head = self.g.repr(frame.right);
                frame.extra = RIGHT;
                (remembered, distance, limit) = (head, 0, 1);
            } else {
                return Ok(false);
            }
        }
    }

    /// O(1), and a look in the memo: the expansion of `ty` is not made yet, and
    /// its parameters are not all variables.
    fn binds_by_unifying(&self, ty: Ty, node: Node) -> bool {
        if node.tag() != CONSTR || node.arity() == 0 || node.head & CLASHES != 0 {
            return false;
        }
        let info = self.types.info(node.a);
        info.flags & ABBREV != 0
            && info.flags & ALIAS == 0
            && info.reserved & PLAIN_PARAMS == 0
            && (info.reserved & PROJECTS == 0 || self.types.open_group)
            && u32::from(info.arity) == node.arity()
            && self.find_expansion(ty, false).0 == NONE
            && (info.flags & INHERITS == 0 || self.inherited_expansion(node, false).0 == NONE)
    }

    /// `pair` to be unified, above a frame that then goes on with the
    /// parameters of the expansion of `ty`, whose descriptor is `node` and
    /// whose instance starts at `base`. O(1).
    fn wait_for(&mut self, pair: [Ty; 2], [ty, base]: [Ty; 2], node: Node, bound: &Bound) {
        let saved = self.saved.len() as u32;
        self.saved.push(node);
        // Four words of the expansion, beside the descriptor.
        self.saved.push(Node {
            head: ty.0,
            level: base.0,
            a: bound.next,
            b: u32::from(bound.unfit) | u32::from(bound.acyclic) << 1,
        });
        self.frames.push(Frame {
            left: Ty(NONE),
            right: Ty(NONE),
            kind: FrameKind::Parameters,
            extra: saved,
        });
        self.push_pair(pair[0], pair[1]);
    }

    /// [`FrameKind::Parameters`], popped: the pair above it was unified.
    pub(super) fn next_parameters(&mut self, frame: Frame) -> Result<(), Clash> {
        let [node, row] = [0, 1].map(|at| self.saved[frame.extra as usize + at]);
        self.saved.truncate(frame.extra as usize);
        let mut bound = Bound {
            next: row.a,
            unfit: row.b & 1 != 0,
            unified: true,
            acyclic: row.b & 2 != 0,
            speculation: None,
        };
        let ty = Ty(row.head);
        if let Some(pair) =
            self.bind_parameters(ty, node, row.level, ExpandMode::Unif, &mut bound)?
        {
            self.wait_for(pair, [ty, Ty(row.level)], node, &bound);
        }
        Ok(())
    }

    /// The parameters of the instance at `base` of the manifest of `ty`, a use
    /// of a type with [`PROJECTS`]: each node of the body that stands for a
    /// part of an argument is linked to that part, lowered to the level of
    /// `ty`, by the type's rows ([`Projected`]). The part is the type as
    /// written, not expanded, that the first parameter with it has: what
    /// `subst` leaves there (compiler/ml/ctype.ml:1129-1130), since
    /// `unify_var` links a variable to its argument and unifies what comes
    /// later with that.
    ///
    /// An argument that has to be expanded for a row, and is itself a use of
    /// such a type, waits on a stack of its own: uses nested n deep need no
    /// machine stack. No row of a declaration that is accepted needs the
    /// expansion it belongs to (CHECKER_REWRITE 10.21), so it ends.
    ///
    /// A use whose argument has another structure is no instance: its
    /// arguments are unified as `subst` does it, which binds a variable or is
    /// a clash ([`Checker::unify_arguments`]). That is a use written in a
    /// constraint (`type rec t<'a> = 'b constraint 'a = (t<'c>, 'b)`), which
    /// nothing checks. 1 step a row, the expansions its arguments need, and one
    /// [`Checker::lower`] a node linked. (R5a-8)
    fn project(&mut self, ty: Ty, base: u32) -> Result<(), Clash> {
        let (under, found) = (self.projections.len(), self.projected.len());
        let level = self.g.level;
        let row = self.types.projected_of[self.g.nodes[ty.0 as usize].a as usize][0];
        self.projections.push(Projection {
            ty,
            base,
            row,
            found: found as u32,
        });
        let result = self.project_rows(under);
        self.g.level = level;
        self.projections.truncate(under);
        self.projected.truncate(found);
        result
    }

    /// The loop of `Checker::project`, which states its cost: until the
    /// expansions above `under` are done.
    fn project_rows(&mut self, under: usize) -> Result<(), Clash> {
        while let Some(&projection) = self.projections.last() {
            #[cfg(test)]
            super::steps::tick();
            if self.projections.len() == under {
                break;
            }
            let Projection {
                ty,
                base,
                row: at,
                found,
            } = projection;
            let node = self.g.nodes[ty.0 as usize];
            let [first, len] = self.types.projected_of[node.a as usize];
            if at == first + len {
                self.projections.pop();
                self.projected.truncate(found as usize);
                continue;
            }
            let row = self.types.projected[at as usize];
            let value = if row.parent == NONE {
                self.g.lists[(node.b + 1 + row.at) as usize]
            } else {
                // A child of what an earlier row found: that expanded first.
                let from = (found + row.parent) as usize;
                let head = self.g.repr(self.projected[from]);
                self.projected[from] = head;
                let source = self.g.nodes[head.0 as usize];
                let info = match source.tag() {
                    CONSTR => self.types.info(source.a),
                    _ => ABSTRACT,
                };
                if info.flags & ABBREV != 0
                    && info.reserved & PROJECTS != 0
                    && source.head & CLASHES == 0
                {
                    let mut known = self.find_expansion(head, false);
                    if known.0 == NONE && info.flags & INHERITS != 0 {
                        known = self.inherited_expansion(source, false);
                    }
                    if known.0 == NONE {
                        self.begin_projection(head, source, info, from);
                        continue;
                    }
                }
                let next = self.expand_once(head, ExpandMode::Unif)?;
                if next.0 != NONE && self.g.repr(next) != head {
                    self.projected[from] = next;
                    continue;
                }
                let shape = self.types.projected[(first + row.parent) as usize].shape;
                let shape = self.g.template_nodes[shape as usize];
                let same = |left: Node, right: Node| {
                    let kind = |node: Node| (node.tag(), node.arity(), node.head & EXTENDED);
                    kind(left) == kind(right) && (left.tag() != CONSTR || left.a == right.a)
                };
                if !same(source, shape) {
                    self.unify_arguments(ty, base)?;
                    self.projections.pop();
                    self.projected.truncate(found as usize);
                    continue;
                }
                self.child(source, row.at).ok_or(Clash)?
            };
            self.projections.last_mut().expect("under way").row += 1;
            let value = self.g.repr(value);
            self.projected.push(value);
            if row.node == NONE {
                continue;
            }
            let param = Ty(base + row.node);
            self.g.link(param, value);
            if self.g.nodes[value.0 as usize].level > node.level {
                self.lower(value, node.level)?;
            }
        }
        Ok(())
    }

    /// The types of the parameters of the instance at `base` of the manifest
    /// of a constructor `node`, each linked to what its arguments have there, as [`Checker::unify_arguments`] does without the occurrence
    /// test of a variable that is new. `false` when an argument has another
    /// structure as it stands, or two nodes where the parameters have one:
    /// what is linked then is what the unification starts with. 1 step a node
    /// of the parameters, and one [`Checker::lower`] a variable. (R5a-8)
    fn bind_fitting(&mut self, node: Node, base: u32) -> bool {
        let manifest = self.types.manifests[self.types.info(node.a).manifest as usize];
        let under = self.projected.len();
        for index in (0..node.arity()).rev() {
            #[cfg(test)]
            super::steps::tick();
            let root = self.types.roots[(manifest.params + index) as usize];
            let argument = self.g.lists[(node.b + 1 + index) as usize];
            debug_assert_ne!(root.0 & RELATIVE, 0, "a parameter is a node of the template");
            self.projected.extend([argument, Ty(base + (root.0 & !RELATIVE))]);
        }
        let mut fits = true;
        while fits && self.projected.len() > under {
            #[cfg(test)]
            super::steps::tick();
            let param = self.projected.pop().expect("a parameter");
            let argument = self.projected.pop().expect("its argument");
            let [param, argument] = [param, argument].map(|ty| self.g.repr(ty));
            if param == argument {
                continue;
            }
            let [left, right] = [argument, param].map(|ty| self.g.nodes[ty.0 as usize]);
            if param.0 >= base && right.tag() == VAR {
                self.g.link(param, argument);
                fits = left.level <= node.level || self.lower(argument, node.level).is_ok();
                continue;
            }
            let plain = match left.tag() {
                TUPLE => true,
                CONSTR => left.a == right.a && self.types.info(left.a).flags & (ABBREV | ALIAS) == 0,
                _ => false,
            };
            let kind = |node: Node| (node.tag(), node.arity(), node.head & EXTENDED);
            if !plain
                || param.0 < base
                || kind(left) != kind(right)
                || left.head & EXTENDED != 0
            {
                fits = false;
                continue;
            }
            // One node, as after a unification: the body has the argument's.
            self.g.link(param, argument);
            fits = left.level <= node.level || self.lower(argument, node.level).is_ok();
            for index in (0..left.arity()).rev() {
                let pair = [left, right].map(|node| self.child(node, index).expect("a child"));
                self.projected.extend(pair);
            }
        }
        self.projected.truncate(under);
        fits
    }

    /// The expansion of `ty`, a use of a type with [`PROJECTS`] whose arguments
    /// are no instance of its parameters: these are unified with the arguments
    /// (compiler/ml/ctype.ml:1130). Not those of the instance at `base`: rows
    /// have linked some of its nodes to parts of the arguments, so that a
    /// parameter would be unified with itself and bind nothing that the body
    /// has of it. A second instance is made and the first body linked to it.
    /// O(template), 1 step a parameter and the unifications. (R5a-8)
    #[cold]
    fn unify_arguments(&mut self, ty: Ty, base: u32) -> Result<(), Clash> {
        let node = self.g.nodes[ty.0 as usize];
        let info = self.types.info(node.a);
        let manifest = self.types.manifests[info.manifest as usize];
        let fresh = self.g.nodes.len() as u32;
        let level = std::mem::replace(&mut self.g.level, node.level);
        self.g.instance(manifest.template);
        let chain = if info.flags & INHERITS != 0 && node.arity() != 0 {
            self.chain_entry(node.b, ty, node.a)
        } else {
            NONE
        };
        let cells = info.flags & OPEN_ROW != 0;
        if self.memo.live != 0 || chain != NONE || cells {
            self.link_memorized(fresh as usize, chain, cells);
        }
        self.g.level = level;
        for index in 0..node.arity() {
            #[cfg(test)]
            super::steps::tick();
            let root = self.types.roots[(manifest.params + index) as usize];
            debug_assert_ne!(root.0 & RELATIVE, 0, "a parameter is a node of the template");
            let param = Ty(fresh + (root.0 & !RELATIVE));
            let argument = self.g.lists[(node.b + 1 + index) as usize];
            self.expansion_unified = true;
            self.unify(&mut Declines, param, argument)?;
        }
        // A body that is a parameter, or part of one, can be linked by a row:
        // to what the second has there too.
        let [first, second] = [base, fresh].map(|base| self.g.repr(relocate(manifest.body, base)));
        if first.0 >= base && first.0 < fresh {
            self.g.link(first, second);
        }
        Ok(())
    }

    /// The expansion of `ty`, whose use of a type with [`PROJECTS`] was not
    /// expanded yet, is under way above the others, and [`Checker::projected`]
    /// has its body at `from`. The first half of [`Checker::subst`]: the memo
    /// written, one instance of the manifest. O(template).
    fn begin_projection(&mut self, ty: Ty, node: Node, info: TypeInfo, from: usize) {
        let manifest = self.types.manifests[info.manifest as usize];
        let base = self.g.nodes.len() as u32;
        let body = if manifest.body.0 & RELATIVE != 0 {
            Ty(base + (manifest.body.0 & !RELATIVE))
        } else {
            manifest.body
        };
        self.memorize(ty, body, false);
        let chain = if info.flags & INHERITS != 0 && node.arity() != 0 {
            self.chain_entry(node.b, ty, node.a)
        } else {
            NONE
        };
        let level = std::mem::replace(&mut self.g.level, node.level);
        let first = self.g.nodes.len();
        self.g.instance(manifest.template);
        let cells = info.flags & OPEN_ROW != 0;
        if self.memo.live != 0 || chain != NONE || cells {
            self.link_memorized(first, chain, cells);
        }
        self.g.level = level;
        self.projected[from] = body;
        self.projections.push(Projection {
            ty,
            base,
            row: self.types.projected_of[node.a as usize][0],
            found: self.projected.len() as u32,
        });
    }

    /// The head of `ty` after every expansion `mode` allows: a loop of
    /// [`Checker::expand_once`], O(expansions), O(1) machine stack. Returns
    /// the representative it stops at. `try_expand_head`,
    /// compiler/ml/ctype.ml:1267-1325. In `Safe` mode a clash inside one step
    /// is undone with a speculation opened for that step only when the
    /// type's parameters are constrained. [`ExpandMode::Unif`] is
    /// [`Checker::expand_head_unif`]. (R3b)
    ///
    /// A clash this function swallows takes its trace with it
    /// (`Checker::trace` is cut back to its length before the call:
    /// OCaml's exception carries its own, CHECKER_REWRITE 8.6, decision
    /// 25). A chain longer than [`LONG_CHAIN`] goes on in
    /// `Checker::expand_long`, which ends on a chain that comes back to
    /// itself. (R5a-3)
    pub fn expand_head(&mut self, ty: Ty, mode: ExpandMode) -> Result<Ty, Clash> {
        if mode == ExpandMode::Rigid {
            return self.expand_head_rigid(ty);
        }
        let original = self.g.repr(ty);
        if mode == ExpandMode::Unif {
            let head = self.expand_head_unif(original)?;
            if head != original && self.gadt & super::unify::GADT_MEMBER != 0 {
                self.expanded_instance(original, head);
            }
            return Ok(head);
        }
        let mut head = original;
        let mut left = LONG_CHAIN;
        let trace = self.trace.len();
        let ended = loop {
            #[cfg(test)]
            super::steps::tick();
            let next = match self.expand_once(head, mode) {
                Ok(next) => next,
                Err(Clash) => break Err(Clash),
            };
            if next.0 == NONE {
                break Ok(());
            }
            let next = self.g.repr(next);
            // A memo naming the node itself (PR#7324, ctype.ml:1202).
            if next == head {
                break Ok(());
            }
            head = next;
            left -= 1;
            if left == 0 {
                let (end, ended) = self.expand_long(head, mode);
                head = end;
                break ended;
            }
        };
        if ended.is_err() {
            self.trace.truncate(trace);
            // `expand_head_opt` backtracks and returns the type it was
            // given (compiler/ml/ctype.ml:1323-1329). `try_expand_safe`
            // turns a clash into `Cannot_expand` (1259-1264): the head is
            // the last type reached. (`Rigid` went to `expand_head_rigid`
            // above.)
            if mode == ExpandMode::Opt {
                return Ok(original);
            }
        }
        // The chain of the expansions (ctype.ml:1271-1276): a compare of
        // two registers, and one load of `gadt` when the head expanded.
        // Not in `Opt`: `try_expand_head_opt` has no such step
        // (ctype.ml:1319-1321).
        if head != original && mode != ExpandMode::Opt && self.gadt & super::unify::GADT_MEMBER != 0 {
            self.expanded_instance(original, head);
        }
        Ok(head)
    }

    /// `expand_head_rigid` (compiler/ml/ctype.ml:3180-3185):
    ///
    /// ```text
    /// let expand_head_rigid env ty =
    ///   let old = !(rigid_variants ()) in
    ///   rigid_variants () := true;
    ///   let ty' = expand_head env ty in
    ///   rigid_variants () := old;
    ///   ty'
    /// ```
    ///
    /// [`Checker::expand_head`] in [`ExpandMode::Safe`] with
    /// `Extras::rigid_variants` set for the call and put back after it:
    /// the flag is read by `Checker::unify_row_field` only, which an
    /// expansion reaches when it unifies a constrained parameter with
    /// its argument. Two byte writes and the cost of the `Safe` call.
    /// Out of line: `expand_head` is called with a constant mode
    /// everywhere else, and its one test of this mode folds away. (R3i,
    /// built in the tenth skeleton turn)
    #[inline(never)]
    fn expand_head_rigid(&mut self, ty: Ty) -> Result<Ty, Clash> {
        let old = std::mem::replace(&mut self.extras.rigid_variants, true);
        let head = self.expand_head(ty, ExpandMode::Safe);
        self.extras.rigid_variants = old;
        head
    }

    /// `try_expand_head`'s second half (compiler/ml/ctype.ml:1271-1276):
    /// `match Env.gadt_instance_level env ty' with None -> () | Some lv
    /// -> Env.add_gadt_instance_chain env lv ty`, for `ty` that expanded
    /// to the head `head`, whatever the tracing flag. Called behind
    /// `GADT_MEMBER`. One [`Checker::instance_level`] and at most one
    /// [`Checker::add_instance_chain`]. Cold. (R3s)
    #[cold]
    #[inline(never)]
    pub(super) fn expanded_instance(&mut self, ty: Ty, head: Ty) {
        let lv = self.instance_level(head);
        if lv != 0 {
            self.add_instance_chain(lv, ty);
        }
    }

    /// [`Checker::expand_head`] in [`ExpandMode::Unif`] (`expand_head_unif`,
    /// compiler/ml/ctype.ml:1279): the same loop of [`Checker::expand_once`]
    /// with a clash of a step returned as the caller's, so no mode is tested
    /// on the way. O(expansions), O(1) machine stack. (K4)
    ///
    /// The chain of the expansions (compiler/ml/ctype.ml:1271-1276) is
    /// NOT added here: the two callers add it, [`Checker::expand_head`]
    /// for the mode and `Checker::unify_expanded` for its two sides,
    /// where each already knows whether the head expanded. With the
    /// test in this loop the function is no longer inlined into unify2
    /// (measured: 142 instructions an abbreviation pair; CHECKER_REWRITE
    /// 8.6, decision 111). (R3s)
    pub(super) fn expand_head_unif(&mut self, ty: Ty) -> Result<Ty, Clash> {
        let mut head = self.g.repr(ty);
        for _ in 0..LONG_CHAIN {
            #[cfg(test)]
            super::steps::tick();
            let next = self.expand_once(head, ExpandMode::Unif)?;
            if next.0 == NONE {
                return Ok(head);
            }
            let next = self.g.repr(next);
            // A memo naming the node itself (PR#7324, ctype.ml:1202).
            if next == head {
                return Ok(head);
            }
            head = next;
        }
        let (head, ended) = self.expand_long(head, ExpandMode::Unif);
        ended.map(|()| head)
    }

    /// The rest of a chain of expansions that is longer than
    /// [`LONG_CHAIN`], from `head` on, `mode` not `Rigid`: the node it
    /// ends at and `Ok`, or the last node reached and `Err` when a step
    /// clashed or when the chain comes back to a node it has passed.
    ///
    /// Only the abbreviations of a recursive group that is not yet checked
    /// for well-foundedness can come back (`type rec b = c and c = b and a
    /// = (b as 'x, c as 'x)`, unified by `update_type` before
    /// `check_well_founded`, compiler/ml/typedecl.ml:1588-1616). OCaml
    /// overflows its stack on that program; here it is a clash, so the
    /// unit is refused. The expansion of a node is memorized, so a chain
    /// that comes back repeats its NODES, and one remembered node, moved
    /// up each time the distance from it has doubled, is met again
    /// (Brent's cycle test): no table and no write. Cost: 1 step an
    /// expansion, at most four times the nodes of the chain when it comes
    /// back, and its length when it ends. (R5a-3)
    #[cold]
    #[inline(never)]
    fn expand_long(&mut self, mut head: Ty, mode: ExpandMode) -> (Ty, Result<(), Clash>) {
        let mut remembered = head;
        let (mut distance, mut limit) = (0u32, 1u32);
        loop {
            #[cfg(test)]
            super::steps::tick();
            let next = match self.expand_once(head, mode) {
                Ok(next) => next,
                Err(Clash) => return (head, Err(Clash)),
            };
            if next.0 == NONE {
                return (head, Ok(()));
            }
            let next = self.g.repr(next);
            if next == head {
                return (head, Ok(()));
            }
            if next == remembered {
                return (head, Err(Clash));
            }
            head = next;
            distance += 1;
            if distance == limit {
                remembered = head;
                distance = 0;
                limit = limit.saturating_mul(2);
            }
        }
    }

    /// An instance of a template that drops variable names, as the old
    /// checker's does (`copy_type_desc`, compiler/ml/btype.ml:510; R3b makes
    /// `Graph::instance` and `Graph::copy` write no name), with the
    /// copy-time lookup of O11: when
    /// `memo.live` is 0 this is `Graph::instance` and costs it plus one load
    /// and one untaken branch; otherwise one more pass over the new nodes,
    /// one `find_repr` per nullary constructor, each hit rewriting the new
    /// node into a link (`Some ty when repr ty != t -> Tlink ty`,
    /// compiler/ml/ctype.ml:782). (R3b)
    pub fn instance(&mut self, template: Template) -> Ty {
        if self.memo.live == 0 {
            return self.g.instance(template);
        }
        let first = self.g.nodes.len();
        let root = self.g.instance(template);
        self.link_memorized(first, NONE, false);
        root
    }

    /// The general copy with the same lookup: `Graph::copy` when
    /// `memo.live` is 0 and the graph has no descriptor row, otherwise the
    /// pass of [`Checker::link_memorized`]: one `find_repr` per copied
    /// nullary constructor, and with descriptor rows the duplicate of the
    /// cells of every copied field whose row ends in a copied variable
    /// (`Checker::dup_cell`). compiler/ml/ctype.ml:744-797. (R3b, R3e)
    pub fn copy(&mut self, root: Ty) -> Ty {
        if self.memo.live == 0 && self.extras.descriptors.is_empty() {
            return self.g.copy(root);
        }
        let first = self.g.nodes.len();
        let copied = self.g.copy(root);
        self.extras.copying = true;
        self.link_memorized(first, NONE, !self.extras.descriptors.is_empty());
        self.extras.copying = false;
        copied
    }

    /// O(nodes made since `first`): one step a node, one `find_repr` per
    /// nullary constructor. Each hit becomes a link to the memorized node
    /// (`Some ty when repr ty != t -> Tlink ty`, compiler/ml/ctype.ml:782):
    /// the memorized node is older than every node made since `first`, so
    /// the test against the copy itself always holds. A nullary
    /// constructor has no children, so rewriting it after the copy is the
    /// copy OCaml makes. The nodes are fresh: no trail entry.
    ///
    /// With `chain` (a [`Chains`] row: the copy is an expansion's, of an
    /// [`INHERITS`] type) the same pass hands each constructor with
    /// arguments to [`Checker::inherit`]; with `NONE` (an instance or a
    /// copy outside an expansion, `abbreviations = ref Mnil`) such a node
    /// costs the one test it cost before.
    ///
    /// With `cells` (the copy has a field whose cell it must duplicate: an
    /// [`OPEN_ROW`] expansion, `Checker::instance_open`, a copy of a graph
    /// that has fields) each field node goes to `Checker::dup_cell`, each
    /// variant node of a copy to `Checker::copy_refs` (R3n), and
    /// the session ends after the pass; a node that is not a constructor
    /// costs one more test, a constructor nothing. (R3e)
    pub(super) fn link_memorized(&mut self, first: usize, chain: u32, cells: bool) {
        // The pass makes nodes (duplicated cells): they are not visited.
        let end = self.g.nodes.len();
        if cells {
            self.begin_cell_session();
        }
        for index in first..end {
            self.memorized_node(index, first, chain, cells);
        }
        if cells {
            self.end_cell_session();
        }
    }

    /// One node of the pass of [`Checker::link_memorized`]: node `index`
    /// of a copy session whose first node is `first`. Its cost and its
    /// arms are that function's; it is the body of its loop, apart so
    /// that `Checker::instance_poly` runs the same pass inside a cell
    /// session of its own (R3q). One step.
    #[inline(always)]
    pub(super) fn memorized_node(&mut self, index: usize, first: usize, chain: u32, cells: bool) {
        #[cfg(test)]
        super::steps::tick();
        let node = self.g.nodes[index];
        if node.tag() != CONSTR {
            if cells && node.head & super::segment::EXTENDED != 0 {
                match self.extras.descriptors[node.a as usize] {
                    super::segment::ExtraDescriptor::Field { .. } => {
                        self.dup_cell(Ty(index as u32), node, first as u32)
                    }
                    // The references of a copied variant row (R3n).
                    super::segment::ExtraDescriptor::Variant(_) if self.extras.copying => {
                        self.name_row_variable(node, first as u32);
                        self.copy_refs(Ty(index as u32), node, first as u32)
                    }
                    _ => {}
                }
            }
            return;
        }
        if node.arity() != 0 {
            if chain != NONE {
                self.inherit(Ty(index as u32), node, chain);
            }
            return;
        }
        let target = self.find_repr(node.a);
        if target.0 != NONE {
            self.g.nodes[index] = link_node(node, target);
        }
    }

    /// O(1) amortized: the row of the memo reference at list index `slot`
    /// (slot 0 of the node being expanded), made when it has none (no
    /// entry, no parent; `by_slot` grows to `slot + 1`), with its entry set
    /// to `node` and `entry` (the node's type index, with [`ENTRY_PRIVATE`]
    /// for a private expansion): `memorize_abbrev` (compiler/ml/btype.ml:629)
    /// for the part of the list a copy reads. The row's `parent` is kept:
    /// the entry is put in front of what the reference held. One table
    /// load, one row write, one step. (R3m)
    fn chain_entry(&mut self, slot: u32, node: Ty, entry: u32) -> u32 {
        #[cfg(test)]
        super::steps::tick();
        let chains = &mut self.memo.chains;
        let mut row = chains.by_slot.get(slot as usize).copied().unwrap_or(NONE);
        if row == NONE {
            row = chains.push(slot, NONE);
        }
        let chain = &mut chains.rows[row as usize];
        chain.node = node;
        chain.type_index = entry;
        chains.enter(entry & !ENTRY_PRIVATE);
        row
    }

    /// One constructor with arguments, `node` at handle `copy`, that the
    /// expansion whose row is `chain` has just copied
    /// (compiler/ml/ctype.ml:778-799). When the node's type has none of
    /// [`ABBREV`], [`PRIVATE`], [`ALIAS`] nothing is done (one `TypeInfo`
    /// load): no entry can name a type that does not expand, and the node
    /// is never expanded. Otherwise the node [`Checker::ancestor`] finds from
    /// `chain` makes `copy` a link to it ([`link_node`]; the copy is newer
    /// than every row's node). When it finds none, the copy gets a row of
    /// its own with `parent = chain` and no entry (`Mlink !abbreviations`,
    /// ctype.ml:796-798; `by_slot` grows to its slot 0).
    /// Cost: one step per row visited, at most the length of the chain,
    /// which is the number of expansions in progress above this copy that
    /// did not link; then one row push. No allocation beyond the two pools'
    /// growth. (R3m)
    fn inherit(&mut self, copy: Ty, node: Node, chain: u32) {
        if self.types.info(node.a).flags & (ABBREV | PRIVATE | ALIAS) == 0 {
            return;
        }
        let target = self.ancestor(chain, node.a);
        if target.0 != NONE {
            // `Some ty when repr ty != t -> Tlink ty` (ctype.ml:782).
            self.g.nodes[copy.0 as usize] = link_node(node, target);
            return;
        }
        // `Mlink !abbreviations` (ctype.ml:796-798).
        self.memo.chains.push(node.b, chain);
    }

    /// The expansion an inherited entry memorizes for constructor
    /// descriptor `node` (arguments, an [`INHERITS`] type, slot 0 empty or
    /// not visible to this lookup), or `NONE`: `find_expans` going on
    /// through `Mlink` (compiler/ml/btype.ml:612-619). Walk from the
    /// `parent` of the node's own row (no row: `NONE` after one table
    /// load); the first row whose slot holds a node, whose type index
    /// without [`ENTRY_PRIVATE`] is the node's, and which is public or
    /// looked up privately (`lte_public`, btype.ml:606-610), gives what its
    /// slot holds. O(1) for a type without an entry ([`Chains::has`]), else
    /// one step per row visited. (R3m)
    pub(super) fn inherited_expansion(&self, node: Node, private: bool) -> Ty {
        #[cfg(test)]
        super::steps::tick();
        let chains = &self.memo.chains;
        if !chains.has(node.a) {
            return Ty(NONE);
        }
        let mut at = match chains.by_slot.get(node.b as usize) {
            Some(&own) if own != NONE => chains.rows[own as usize].parent,
            _ => return Ty(NONE),
        };
        while at != NONE {
            #[cfg(test)]
            super::steps::tick();
            if at & OWN_LINK != 0 {
                // Never an entry of a type with arguments: passed, unless a
                // cleanup emptied it (`Mnil`).
                match self.memo.own.get((at & !OWN_LINK) as usize) {
                    Some(row)
                        if row.expansion.0 == NONE
                            || row.generation & !1 == self.memo.own_generation =>
                    {
                        at = row.parent;
                        continue;
                    }
                    _ => return Ty(NONE),
                }
            }
            let row = chains.rows[at as usize];
            let held = self.g.lists[row.slot as usize];
            if held.0 != NONE
                && row.type_index & !ENTRY_PRIVATE == node.a
                && (private || row.type_index & ENTRY_PRIVATE == 0)
            {
                return held;
            }
            at = row.parent;
        }
        Ty(NONE)
    }

    /// O(1): a cleanup emptied the reference at list index `slot`
    /// (`abbr := Mnil`, compiler/ml/btype.ml:626): its row, when it has
    /// one, loses its `parent`. The entry is already dead (the slot is
    /// empty) and the row stays, because the copies its expansion made
    /// still continue with it and see the entry a later expansion writes.
    /// One table load, at most one row write. (R3m)
    fn cut_chain(&mut self, slot: u32) {
        let chains = &mut self.memo.chains;
        if let Some(&row) = chains.by_slot.get(slot as usize)
            && row != NONE
        {
            chains.rows[row as usize].parent = NONE;
        }
    }

    /// `abbrev := Mnil` of one constructor, whose memo is at list index `slot`
    /// (`generalize_expansive`, compiler/ml/ctype.ml:654), and
    /// [`Checker::cut_chain`] for it as a cleanup does. O(1). (R5b-1)
    pub(super) fn forget_expansion(&mut self, slot: u32) {
        let memo = &mut self.g.lists[slot as usize];
        if memo.0 != NONE {
            *memo = Ty(NONE);
            self.cut_chain(slot);
        }
    }

    /// Lower every node reachable from `root` to at most `level`
    /// (`update_level`, compiler/ml/ctype.ml:584-640). When
    /// `types.scoped` is 0 this is `Graph::lower` plus one compare. Otherwise
    /// each constructor node above `level` costs one `TypeInfo` load; a node
    /// whose type's scope is above `level` is replaced by its expansion
    /// (a link, then the walk continues on the expansion) or is a clash.
    /// The walk is tried without expanding constructors that have arguments,
    /// and, after a clash, restored and run again expanding them: the
    /// speculation for that is opened only on this path. In `Mode::Explain`
    /// outside a speculation whose owner restores ([`Checker::occur_first`])
    /// the second pass runs as OCaml's does, outside any snapshot: a clash
    /// keeps what it wrote and pushes the escaping pair on
    /// [`Checker::trace`] ([`Checker::escape_pair`]). The choice costs one
    /// compare of the mode, on the clash path only. Explicit stack. (R3d, R3k)
    #[inline]
    pub fn lower(&mut self, root: Ty, level: u32) -> Result<(), Clash> {
        if self.types.scoped == 0 {
            self.g.lower(root, level);
            return Ok(());
        }
        // The outer `update_level` (compiler/ml/ctype.ml:633-640): nothing
        // to do, and no snapshot, when the root is not above `level`.
        let root = self.g.repr(root);
        if self.g.nodes[root.0 as usize].level <= level {
            return Ok(());
        }
        // First without expanding constructors that have arguments; after a
        // clash, `backtrack snap` (a restore with its memo cleanup) and once
        // more expanding them.
        let token = self.g.speculate();
        if self.lower_scoped(root, level, false).is_ok() {
            self.g.keep(token);
            return Ok(());
        }
        self.restore(token);
        // OCaml runs the second pass outside the snapshot and leaves what a
        // failed one wrote ("Levels should be restored", ctype.ml:599), and
        // `unify1_var` puts back the variable's descriptor only
        // (ctype.ml:2223-2225). That is observable in the explaining mode
        // (CHECKER_REWRITE 8.6, decision 14), where nothing restores.
        if self.occur_first() {
            let trace_base = self.trace.len();
            return self
                .lower_scoped(root, level, true)
                .map_err(|escaping| self.escape_pair(trace_base, escaping, level));
        }
        // Elsewhere nothing reads either: `Mode::Success` reports no trace,
        // and an owner's speculation restores. A clash leaves the graph as
        // it was before the call: the writes are undone, the memos are kept
        // as OCaml keeps them (no `backtrack`).
        let token = self.g.speculate();
        match self.lower_scoped(root, level, true) {
            Ok(()) => {
                self.g.keep(token);
                Ok(())
            }
            Err(_) => {
                self.g.restore(token);
                Err(Clash)
            }
        }
    }

    /// The failure of a kept second pass in the explaining mode:
    /// `raise (Unify [(ty, newvar2 level)])` (compiler/ml/ctype.ml:600).
    /// The trace is cut back to `trace_base` (that `Unify` is the whole
    /// trace of `update_level`) and gets the escaping node and one new
    /// variable at `level`; an enclosing unification puts its own pairs
    /// before them ([`Checker::explain_failure`] rotates the inner entries
    /// last). O(1) amortized: one node and one trace entry.
    #[cold]
    fn escape_pair(&mut self, trace_base: usize, escaping: Ty, level: u32) -> Clash {
        self.trace.truncate(trace_base);
        let var = self.g.push(Node {
            head: VAR,
            level,
            a: NONE,
            b: 0,
        });
        self.trace.push([escaping, var]);
        Clash
    }

    /// One pass of the inner `update_level env level expand`
    /// (compiler/ml/ctype.ml:584-630) from representative `root`, on
    /// [`Checker::frames`] above the length it finds (an expansion inside
    /// the walk may lower or unify, and those use the stack above it).
    /// Cost: one step and one node load per popped entry, one `TypeInfo`
    /// load per constructor above `level`, one push per child; each
    /// expansion is one [`Checker::expand_once`] and one link. A node
    /// above `level` that is not a constructor costs one test of the
    /// extended bit of the head already loaded; an extended one (an
    /// object, a field, a polymorphic type, a variant, a package) one
    /// descriptor load; a variant what [`Checker::lower_row_name`] says,
    /// and its chain is walked in line (`Checker::push_row_children`:
    /// an inner node of a chain is not read for its name,
    /// compiler/ml/btype.ml:229-241). Nodes are
    /// visited in OCaml's order (children pushed last first). On a clash the
    /// stack is cut back to where it was and the error is the constructor
    /// that clashed; the caller undoes or keeps the writes.
    fn lower_scoped(&mut self, root: Ty, level: u32, expand: bool) -> Result<(), Ty> {
        let base = self.frames.len();
        self.push_lowering(root);
        let result = self.lower_scoped_loop(base, level, expand);
        self.frames.truncate(base);
        result
    }

    /// The loop of [`Checker::lower_scoped`]: pops entries above `base`.
    /// Its cost is the caller's.
    fn lower_scoped_loop(&mut self, base: usize, level: u32, expand: bool) -> Result<(), Ty> {
        // `Env.gadt_instance_level env ty` (ctype.ml:587-589) is asked
        // only in a unit that has a member: one load a call, read again
        // after an expansion, which can add the first. (R3s)
        let mut members = self.gadt & super::unify::GADT_MEMBER != 0;
        while self.frames.len() > base {
            let frame = self.frames.pop().expect("entry above base");
            let ty = self.g.repr(frame.left);
            #[cfg(test)]
            super::steps::tick();
            let node = self.g.nodes[ty.0 as usize];
            if frame.extra == IN_LINE {
                // A `more` that is a variant: `iter_row` goes on in it
                // (`| Tvariant row -> iter_row f row`, btype.ml:238) and
                // does not hand the node to `update_level`: its level
                // stays, and its children. OCaml never reads that level;
                // `Graph::generalize` does and stops at a generic node, so
                // one that a copy left generic is lowered.
                if node.level == GENERIC {
                    self.g.write(ty, Node { level, ..node });
                }
                self.push_row_children(node);
                continue;
            }
            if node.level <= level {
                continue;
            }
            // `| Some lv -> if level < lv then raise (Unify [(ty, newvar2
            // level)])` (ctype.ml:587-589), before the node is looked at.
            if members && self.instance_escapes(ty, level) {
                return Err(ty);
            }
            let node = if node.tag() == CONSTR {
                // `level < get_level env p` (ctype.ml:590).
                let escapes = level < self.types.level_of(self.types.info(node.a));
                if escapes || (expand && node.arity() != 0) {
                    // `link_type ty (try_expand_once env ty)`, then the walk
                    // goes on from `ty`, now a link to the expansion
                    // (ctype.ml:593-594, 603-604). A `Unify` raised by the
                    // expansion is not caught there: it is this pass's clash.
                    let expansion = self.expand_once(ty, ExpandMode::Unif).map_err(|_| ty)?;
                    members = self.gadt & super::unify::GADT_MEMBER != 0;
                    let expansion = if expansion.0 == NONE {
                        expansion
                    } else {
                        self.g.repr(expansion)
                    };
                    // A memo naming the node itself (PR#7324,
                    // ctype.ml:1202) is no expansion here: linking a node to
                    // itself would make a cycle.
                    if expansion.0 != NONE && expansion != ty {
                        self.g.link(ty, expansion);
                        self.push_lowering(expansion);
                        continue;
                    }
                    // `Cannot_expand`: a constructor below its scope is a
                    // clash (ctype.ml:596-599).
                    if escapes {
                        return Err(ty);
                    }
                }
                node
            } else if node.head & super::segment::EXTENDED != 0
                && matches!(
                    self.extras.descriptors[node.a as usize],
                    super::segment::ExtraDescriptor::Variant(_)
                )
            {
                // A row whose name is below its scope loses the name
                // (ctype.ml:615-621).
                let node = self.lower_row_name(ty, node, level);
                self.g.write(ty, Node { level, ..node });
                self.push_row_children(node);
                continue;
            } else {
                node
            };
            self.g.write(ty, Node { level, ..node });
            self.push_lowering_children(node);
        }
        Ok(())
    }

    /// Whether representative `ty`, above `level`, is a member of a set
    /// whose level is above `level` (compiler/ml/ctype.ml:587-589). One
    /// [`Checker::instance_level`]. Cold: called in a unit that has a
    /// member. (R3s)
    #[cold]
    #[inline(never)]
    fn instance_escapes(&mut self, ty: Ty, level: u32) -> bool {
        level < self.instance_level(ty)
    }

    /// O(slots): push the children of variant node `node` for
    /// [`Checker::lower_scoped`], last first, as
    /// [`Checker::push_lowering_children`] pushes the slots of an
    /// extended node, except that a `more` slot whose representative is
    /// a variant node is pushed [`IN_LINE`]: the walk goes on over that
    /// node's children whatever its own level (`iter_row`,
    /// compiler/ml/btype.ml:229-241). One descriptor load and one
    /// `VariantRow` load; for the `more` slot one `repr`, one node load
    /// and, for an extended node, one descriptor load.
    fn push_row_children(&mut self, node: Node) {
        let super::segment::ExtraDescriptor::Variant(row) = self.extras.descriptors[node.a as usize] else {
            unreachable!("a variant node");
        };
        let more = self.extras.variants[row as usize].more;
        for index in (0..node.arity()).rev() {
            let ty = self.g.lists[(node.b + index) as usize];
            let mut extra = 0;
            if index == more {
                let next = self.g.repr(ty);
                let next = self.g.nodes[next.0 as usize];
                if next.head & super::segment::EXTENDED != 0
                    && matches!(
                        self.extras.descriptors[next.a as usize],
                        super::segment::ExtraDescriptor::Variant(_)
                    )
                {
                    extra = IN_LINE;
                }
            }
            self.frames.push(Frame { left: ty, right: Ty(NONE), kind: FrameKind::Pair, extra });
        }
    }

    /// O(1) amortized: push one node of a lowering walk on [`Checker::frames`].
    #[inline]
    pub(super) fn push_lowering(&mut self, ty: Ty) {
        self.frames.push(Frame {
            left: ty,
            right: Ty(NONE),
            kind: FrameKind::Pair,
            extra: 0,
        });
    }

    /// O(arity): push the children of `node` last first, so that they are
    /// popped in `iter_type_expr`'s order (compiler/ml/btype.ml:250-257:
    /// an arrow's parameters, then its result). The memo of a constructor
    /// is not a child. An extended node (`TUPLE | EXTENDED`) keeps its
    /// children in its list slots, as a tuple does.
    pub(super) fn push_lowering_children(&mut self, node: Node) {
        match node.tag() {
            ARROW => {
                self.push_lowering(Ty(node.a));
                for index in (0..node.arity()).rev() {
                    let ty = self.g.params[(node.b + index) as usize].ty;
                    self.push_lowering(ty);
                }
            }
            CONSTR => {
                for index in (0..node.arity()).rev() {
                    let ty = self.g.lists[(node.b + 1 + index) as usize];
                    self.push_lowering(ty);
                }
            }
            TUPLE => {
                for index in (0..node.arity()).rev() {
                    let ty = self.g.lists[(node.b + index) as usize];
                    self.push_lowering(ty);
                }
            }
            VAR => {}
            _ => panic!("expected representative descriptor"),
        }
    }

    /// `lower_args` of the old checker (types/ctype.rs:11682; OCaml
    /// compiler/ml/typecore.ml:2335-2342), which an application runs on the
    /// callee's instance: expand the head ([`ExpandMode::Safe`]); while it is
    /// an arrow, lower each parameter to the current level
    /// ([`Checker::lower`]) and go on with the result. O(arrows in the
    /// result chain) expansions plus the lowering. The expansion of a result
    /// that is a nullary abbreviation is what makes that node the nullary
    /// memo's representative (O11). (R3d)
    ///
    /// It traces GADT instances itself (`wrap_trace_gadt_instances env
    /// (lower_args env []) ty`, compiler/ml/typecore.ml:2828), so that
    /// the walk cannot forget to: one load of `Checker::gadt` and one
    /// branch a call. (R3s; CHECKER_REWRITE 8.11, (iv))
    pub fn lower_args(&mut self, root: Ty) {
        let turned_on = self.gadt & super::unify::GADT_LOCAL != 0 && self.trace_on();
        self.lower_args_walk(root);
        self.trace_off(turned_on);
    }

    /// The walk of [`Checker::lower_args`], whose text describes it.
    fn lower_args_walk(&mut self, root: Ty) {
        // `seen` (typecore.ml:2505) as marks of this call's generation: one
        // load and one store per arrow, no list.
        let generation = self.fresh_marks();
        let mut ty = root;
        loop {
            #[cfg(test)]
            super::steps::tick();
            let head = match self.expand_head(ty, ExpandMode::Safe) {
                Ok(head) => head,
                Err(Clash) => unreachable!("a safe expansion does not clash"),
            };
            let index = head.0 as usize;
            if index >= self.marks.len() {
                self.marks.resize(self.g.nodes.len(), 0);
            }
            if self.marks[index] == generation {
                return;
            }
            self.marks[index] = generation;
            let node = self.g.nodes[index];
            if node.tag() != ARROW {
                return;
            }
            // `unify_var env (newvar ()) typ` (typecore.ml:2511): the
            // variable is new, so what remains is the parameter lowered to
            // the current level; OCaml asserts that it cannot fail.
            let level = self.g.level;
            for index in 0..node.arity() {
                let param = self.g.params[(node.b + index) as usize].ty;
                if self.lower(param, level).is_err() {
                    unreachable!("lower_args failed to lower a parameter");
                }
            }
            ty = Ty(node.a);
        }
    }
}

/// O(1): a node that is a link to `target`, keeping `node`'s level.
/// Shared by the memo lookups of `instance` and `copy`. (R3b)
pub(crate) fn link_node(node: Node, target: Ty) -> Node {
    // The form `Graph::link` writes.
    Node {
        head: LINK,
        a: target.0,
        b: 0,
        ..node
    }
}

/// Template reference flag of a node relative to an instance's first node
/// (tc/template.rs, `Template`).
const RELATIVE: u32 = 1 << 30;

/// A row of [`Memo::simple`] that is not live in any generation.
const STALE: SimpleMemo = SimpleMemo {
    node: Ty(NONE),
    expansion: Ty(NONE),
    private_expansion: Ty(NONE),
    generation: 0,
};

#[cfg(test)]
mod tests {
    use super::super::segment::{
        IdentRow, ItemStatus, SchemeRoot, SignatureItemRow, SignaturePools, TypeDecl,
    };
    use super::super::steps;
    use super::*;

    use super::super::graph::{Graph, TUPLE};

    /// A checker at level 1 whose types `0..rows` are abstract.
    fn checker(rows: usize) -> Checker {
        let mut c = Checker::new(Graph::default(), TypeTable::default());
        c.types.rows = vec![ABSTRACT; rows];
        c
    }

    /// A constructor node at `level`.
    fn constr(c: &mut Checker, level: u32, ty: u32, args: &[Ty]) -> Ty {
        let b = c.g.lists.len() as u32;
        c.g.lists.push(Ty(NONE));
        c.g.lists.extend_from_slice(args);
        c.g.push(Node {
            head: CONSTR | (args.len() as u32) << 8,
            level,
            a: ty,
            b,
        })
    }

    /// A variable node at `level`.
    fn var(c: &mut Checker, level: u32) -> Ty {
        c.g.push(Node {
            head: VAR,
            level,
            a: NONE,
            b: 0,
        })
    }

    /// Declare `ty` an abbreviation of `body` over `params`, all generic:
    /// one template of the tuple `(params.., body)`.
    fn abbreviation(c: &mut Checker, ty: u32, params: &[Ty], body: Ty) {
        let b = c.g.lists.len() as u32;
        c.g.lists.extend_from_slice(params);
        c.g.lists.push(body);
        let root = c.g.push(Node {
            head: TUPLE | (params.len() as u32 + 1) << 8,
            level: GENERIC,
            a: 0,
            b,
        });
        let template = c.g.capture(root);
        let first = c.types.roots.len() as u32;
        for &param in params {
            let reference = Ty(c.g.forward[param.0 as usize].target);
            c.types.roots.push(reference);
        }
        c.types.manifests.push(Manifest {
            template,
            params: first,
            body: Ty(c.g.forward[body.0 as usize].target),
        });
        c.types.rows[ty as usize] = TypeInfo {
            manifest: c.types.manifests.len() as u32 - 1,
            arity: params.len() as u16,
            flags: ABBREV,
            ..ABSTRACT
        };
    }

    /// A chain of 10,000 nullary abbreviations (`type t{i} = t{i-1}`):
    /// expanding the last is one loop step and one instance of a two-node
    /// template (the declaration's tuple and the body: two nodes, two list
    /// slots) per abbreviation, and, the nullary memo being live from the
    /// first expansion on, the instance's lookup pass over its two nodes;
    /// again, one step each from the memo, making no node.
    #[test]
    fn expanding_a_chain_of_ten_thousand_abbreviations() {
        let n = 10_000u32;
        let mut c = checker(n as usize + 1);
        for ty in 1..=n {
            let body = constr(&mut c, GENERIC, ty - 1, &[]);
            abbreviation(&mut c, ty, &[], body);
        }
        let last = constr(&mut c, 1, n, &[]);
        let mut head = last;
        let count = steps::scope(|| head = c.expand_head(last, ExpandMode::Safe).unwrap());
        assert!(count <= 7 * u64::from(n) + 1, "{count}");
        assert_eq!(c.g.nodes[head.0 as usize].a, 0);
        assert_eq!(c.memo.live, n);
        let nodes = c.g.nodes.len();
        let count = steps::scope(|| assert_eq!(c.expand_head(last, ExpandMode::Safe).unwrap(), head));
        assert!(count <= u64::from(n) + 1, "{count}");
        assert_eq!(c.g.nodes.len(), nodes);
        // The nullary memo is forgotten in one store.
        assert_eq!(steps::scope(|| c.cleanup_abbrev()), 0);
        assert_eq!(c.memo.live, 0);
        assert_eq!(c.find_repr(n).0, NONE);
    }

    /// The same chain in [`ExpandMode::Unif`], the loop of
    /// [`Checker::expand_head_unif`] (K4): the same bounds, one loop step and
    /// one instance per abbreviation, then one step each from the memo.
    #[test]
    fn expanding_a_chain_of_ten_thousand_abbreviations_in_unif_mode() {
        let n = 10_000u32;
        let mut c = checker(n as usize + 1);
        for ty in 1..=n {
            let body = constr(&mut c, GENERIC, ty - 1, &[]);
            abbreviation(&mut c, ty, &[], body);
        }
        let last = constr(&mut c, 1, n, &[]);
        let mut head = last;
        let count = steps::scope(|| head = c.expand_head_unif(last).unwrap());
        assert!(count <= 7 * u64::from(n) + 1, "{count}");
        assert_eq!(c.g.nodes[head.0 as usize].a, 0);
        let nodes = c.g.nodes.len();
        let count =
            steps::scope(|| assert_eq!(c.expand_head(last, ExpandMode::Unif).unwrap(), head));
        assert!(count <= u64::from(n) + 1, "{count}");
        assert_eq!(c.g.nodes.len(), nodes);
    }

    /// 10,000 constructors with an argument, each expanded once: a cleanup
    /// is one step per memorized slot 0, and forgets all of them.
    #[test]
    fn cleanup_of_ten_thousand_memos_is_linear() {
        let mut c = checker(2);
        let param = var(&mut c, GENERIC);
        abbreviation(&mut c, 1, &[param], param);
        let int = constr(&mut c, 1, 0, &[]);
        let nodes: Vec<Ty> = (0..10_000).map(|_| constr(&mut c, 1, 1, &[int])).collect();
        for &node in &nodes {
            assert_eq!(c.expand_head(node, ExpandMode::Safe).unwrap(), int);
            assert_ne!(c.find_expansion(node, false).0, NONE);
        }
        assert_eq!(steps::scope(|| c.cleanup_abbrev()), 10_000);
        assert!(nodes.iter().all(|&node| c.find_expansion(node, true).0 == NONE));
        assert!(c.memo.memorized.is_empty());
    }

    /// A constructor with 10,000 arguments: the instance (one step per
    /// node and per list slot) and one step per parameter link.
    #[test]
    fn expanding_ten_thousand_parameters_is_linear() {
        let n = 10_000u32;
        let mut c = checker(2);
        let params: Vec<Ty> = (0..n).map(|_| var(&mut c, GENERIC)).collect();
        let body = constr(&mut c, GENERIC, 0, &[]);
        abbreviation(&mut c, 1, &params, body);
        let args: Vec<Ty> = (0..n).map(|_| var(&mut c, 1)).collect();
        let node = constr(&mut c, 1, 1, &args);
        let mut expansion = node;
        let count = steps::scope(|| expansion = c.expand_once(node, ExpandMode::Unif).unwrap());
        // Nodes: the tuple, n parameters, the body; slots: the tuple's n + 1
        // and the body's slot 0; then n links.
        assert!(count <= 3 * u64::from(n) + 4, "{count}");
        assert_eq!(c.g.nodes[expansion.0 as usize].a, 0);
        let first = c.g.nodes.len() as u32 - n - 2 + 1;
        for (index, &arg) in args.iter().enumerate() {
            assert_eq!(c.g.repr(Ty(first + index as u32)), arg);
        }
    }

    /// A chain of `n` one-element tuples around a constructor of type `ty`,
    /// every node at `level`.
    fn tuple_chain(c: &mut Checker, n: u32, level: u32, ty: u32) -> Ty {
        let mut node = constr(c, level, ty, &[]);
        for _ in 1..n {
            let b = c.g.lists.len() as u32;
            c.g.lists.push(node);
            node = c.g.push(Node {
                head: TUPLE | 1 << 8,
                level,
                a: 0,
                b,
            });
        }
        node
    }

    /// A level found later is that of every type of the scope, made before or after; an
    /// earlier scope and one that has a level keep theirs. 1 step a scope.
    #[test]
    fn a_scope_is_closed_for_all_its_types() {
        for n in [1_000u32, 10_000] {
            let mut c = checker(4);
            let outer = c.types.add_scope(0);
            let inner = c.types.add_scope(0);
            let own = c.types.add_scope(7);
            for _ in 3..n {
                c.types.add_scope(0);
            }
            for (at, scope) in [(0, outer), (1, inner), (2, own)] {
                c.types.rows[at].scope = scope;
            }
            assert_eq!(c.types.scoped, 1);
            assert_eq!(steps::scope(|| c.types.close_scopes(inner, 3)), u64::from(n) - 1);
            c.types.rows[3].scope = inner;
            let levels = [0, 1, 2, 3].map(|at| c.types.level_of(c.types.info(at)));
            assert_eq!(levels, [0, 3, 7, 3]);
            assert_eq!(c.types.scoped, n - 1);
            c.types.close_scopes(outer, 2);
            assert_eq!(c.types.level_of(c.types.info(0)), 2);
            assert_eq!(c.types.level_of(c.types.info(1)), 3);
        }
    }

    /// The scoped walk over a 10,000-deep type on a 2 MB stack: one step a
    /// node when nothing escapes, one speculation, closed. When the bottom
    /// node escapes, two passes and two restores, at most 4 steps a node,
    /// and the graph is as it was before the call.
    #[test]
    fn scoped_lowering_of_ten_thousand_nodes() {
        std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let n = 10_000u32;
                let mut c = checker(2);
                c.types.give_level(1, 2);
                let root = tuple_chain(&mut c, n, 3, 0);
                assert_eq!(steps::scope(|| c.lower(root, 1).unwrap()), u64::from(n));
                assert!(c.g.nodes.iter().all(|node| node.level == 1));
                assert!(c.g.trail.is_empty());
                assert_eq!(c.g.speculation_depth, 0);

                let first = c.g.nodes.len();
                let root = tuple_chain(&mut c, n, 3, 1);
                let before = c.g.nodes.clone();
                let count = steps::scope(|| assert!(c.lower(root, 1).is_err()));
                assert!(count <= 4 * u64::from(n), "{count}");
                assert_eq!(c.g.nodes, before);
                assert!(c.g.nodes[first..].iter().all(|node| node.level == 3));
                assert!(c.g.trail.is_empty());
                assert_eq!(c.g.speculation_depth, 0);
                assert!(c.frames.is_empty());
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// A chain of `n` constructors of an abstract scoped type with one
    /// argument (`t1<t1<..t2..>>`, scope 1) around a nullary one whose scope
    /// is above the target (`t2`, scope 2), every node at level 3, lowered
    /// to 1 in the explaining mode outside any speculation: both passes
    /// clash at the bottom. The retry keeps what it wrote (every node of the
    /// chain at 1), the trace is the escaping node against one new variable
    /// at 1, and no speculation stays open (decision 14 of 8.6, R3k).
    fn explained_retry_clash(n: u32) -> u64 {
        let mut c = checker(3);
        c.g.mode = super::super::graph::Mode::Explain;
        c.types.give_level(1, 1);
        c.types.rows[1].arity = 1;
        c.types.give_level(2, 2);
        let escaping = constr(&mut c, 3, 2, &[]);
        let mut root = escaping;
        for _ in 0..n {
            root = constr(&mut c, 3, 1, &[root]);
        }
        let nodes = c.g.nodes.len();
        let count = steps::scope(|| assert!(c.lower(root, 1).is_err()));
        assert_eq!(c.g.nodes.len(), nodes + 1);
        assert!(c.g.nodes[1..nodes].iter().all(|node| node.level == 1));
        assert_eq!(c.g.nodes[escaping.0 as usize].level, 3);
        assert_eq!(c.trace, vec![[escaping, Ty(nodes as u32)]]);
        let var = c.g.nodes[nodes];
        assert_eq!((var.tag(), var.level), (VAR, 1));
        assert_eq!(c.g.speculation_depth, 0);
        assert!(c.frames.is_empty());
        count
    }

    /// [`explained_retry_clash`] at 1,000 and 10,000 constructors on a 2 MB
    /// stack: the steps grow linearly, at most 11 times from one to the
    /// other.
    #[test]
    fn explained_retry_clash_over_ten_thousand_scoped_constructors() {
        std::thread::Builder::new()
            .stack_size(2 * 1024 * 1024)
            .spawn(|| {
                let small = explained_retry_clash(1_000);
                let large = explained_retry_clash(10_000);
                println!("steps: {small} at 1,000, {large} at 10,000");
                assert!(large <= 11 * small, "{small} {large}");
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// 10,000 nodes below their scope, each an abbreviation of the next
    /// (`type t{i} = t{i-1}`, all scoped): the walk expands each once, one
    /// loop step and one instance per abbreviation, and ends on type 0.
    #[test]
    fn scoped_lowering_expands_ten_thousand_abbreviations() {
        let n = 10_000u32;
        let mut c = checker(n as usize + 1);
        for ty in 1..=n {
            let body = constr(&mut c, GENERIC, ty - 1, &[]);
            abbreviation(&mut c, ty, &[], body);
            c.types.give_level(ty, 2);
        }
        let last = constr(&mut c, 3, n, &[]);
        let count = steps::scope(|| c.lower(last, 1).unwrap());
        assert!(count <= 8 * u64::from(n) + 1, "{count}");
        let head = c.g.repr(last);
        assert_eq!(c.g.nodes[head.0 as usize].a, 0);
        assert_eq!(c.g.nodes[head.0 as usize].level, 1);
        assert!(c.g.trail.is_empty());
    }

    /// The expanding retry: a constructor with an argument whose argument
    /// escapes is a clash without expanding, and is replaced by its
    /// expansion on the second pass (`type phantom<'a> = int`).
    #[test]
    fn the_retry_expands_a_constructor_with_arguments() {
        let mut c = checker(3);
        let param = var(&mut c, GENERIC);
        let body = constr(&mut c, GENERIC, 0, &[]);
        abbreviation(&mut c, 1, &[param], body);
        c.types.give_level(2, 2);
        let escaping = constr(&mut c, 3, 2, &[]);
        let phantom = constr(&mut c, 3, 1, &[escaping]);
        c.lower(phantom, 1).unwrap();
        let head = c.g.repr(phantom);
        assert_eq!(c.g.nodes[head.0 as usize].a, 0);
        assert_eq!(c.g.nodes[head.0 as usize].level, 1);
        // The escaping argument is not reached through the expansion.
        assert_eq!(c.g.nodes[escaping.0 as usize].level, 3);
        assert!(c.g.trail.is_empty());
    }

    /// `lower_args` over a chain of 10,000 arrows: one loop step, one
    /// expansion step and one lowering of the parameter (one step: a
    /// variable one level up) per arrow, at most 4 steps an arrow; a chain
    /// whose result is the arrow itself stops at the second visit.
    #[test]
    fn lower_args_over_ten_thousand_arrows() {
        let n = 10_000u32;
        let mut c = checker(1);
        c.g.begin_def();
        let mut ty = var(&mut c, 2);
        for _ in 0..n {
            let param = var(&mut c, 3);
            let b = c.g.params.len() as u32;
            c.g.params.push(super::super::graph::Param {
                ty: param,
                label: NONE,
                loc: NONE,
            });
            ty = c.g.push(Node {
                head: super::super::graph::ARROW | 1 << 8,
                level: 2,
                a: ty.0,
                b,
            });
        }
        let count = steps::scope(|| c.lower_args(ty));
        assert!(count <= 4 * u64::from(n) + 2, "{count}");
        assert!(
            c.g.nodes
                .iter()
                .filter(|node| node.tag() == VAR)
                .all(|node| node.level == 2)
        );
        // `f: 'a => f`: the result is the arrow itself.
        let param = var(&mut c, 2);
        let b = c.g.params.len() as u32;
        c.g.params.push(super::super::graph::Param {
            ty: param,
            label: NONE,
            loc: NONE,
        });
        let cyclic = Ty(c.g.nodes.len() as u32);
        c.g.push(Node {
            head: super::super::graph::ARROW | 1 << 8,
            level: 2,
            a: cyclic.0,
            b,
        });
        assert!(steps::scope(|| c.lower_args(cyclic)) <= 8);
    }

    /// A restore of 10,000 writes is one step a write plus the cleanup, which
    /// forgets both memos; a restore with nothing written keeps them
    /// (compiler/ml/btype.ml:773-781).
    #[test]
    fn restore_cleans_the_memos_after_a_write() {
        let mut c = checker(3);
        let body = constr(&mut c, GENERIC, 0, &[]);
        abbreviation(&mut c, 1, &[], body);
        let param = var(&mut c, GENERIC);
        abbreviation(&mut c, 2, &[param], param);
        let nullary = constr(&mut c, 1, 1, &[]);
        let int = constr(&mut c, 1, 0, &[]);
        let unary = constr(&mut c, 1, 2, &[int]);
        c.expand_head(nullary, ExpandMode::Safe).unwrap();
        c.expand_head(unary, ExpandMode::Safe).unwrap();
        let token = c.g.speculate();
        assert_eq!(steps::scope(|| c.restore(token)), 0);
        assert_eq!(c.find_repr(1), nullary);
        assert_ne!(c.find_expansion(unary, false).0, NONE);
        let token = c.g.speculate();
        let v = var(&mut c, 1);
        for level in 0..10_000 {
            c.g.write(v, Node { level, ..c.g.nodes[v.0 as usize] });
        }
        // 10,000 restored writes and one memorized slot 0.
        assert_eq!(steps::scope(|| c.restore(token)), 10_001);
        assert_eq!(c.g.nodes[v.0 as usize].level, 1);
        assert_eq!(c.find_repr(1).0, NONE);
        assert_eq!(c.find_expansion(unary, false).0, NONE);
        assert_eq!(c.memo.live, 0);
    }

    /// `from_segment` is one pass: one step per `paths` row and one per
    /// parameter root of a manifest, on 10,000 declarations.
    #[test]
    fn table_from_ten_thousand_declarations_is_one_pass() {
        let n = 10_000u32;
        let (mut identifiers, mut paths, mut items, mut decls, mut roots) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for i in 0..n {
            identifiers.push(IdentRow {
                name: 0,
                stamp: i as i32 + 1,
                flags: 0,
                scope: i,
            });
            paths.push(PathRow::Ident(i));
            items.push(SignatureItemRow {
                ident: i,
                declaration: i,
                kind: SignatureKind::Type,
                status: ItemStatus::Ordinary,
            });
            let params = roots.len() as u32;
            roots.push(SchemeRoot {
                template: 0,
                ty: Ty(RELATIVE | 1),
            });
            roots.push(SchemeRoot {
                template: 0,
                ty: Ty(RELATIVE | 2),
            });
            // Declaration 0 is private and abstract, 1 a private record.
            decls.push(TypeDecl {
                kind: if i == 1 {
                    DeclarationKind::Record
                } else {
                    DeclarationKind::Abstract
                },
                flags: 16 | u8::from(i < 2),
                arity: 1,
                params,
                manifest: params + 1,
                members: 0,
                member_len: 0,
                path: i,
                loc: NONE,
                variance: 0,
            });
        }
        // A path bound outside the segment.
        identifiers.push(IdentRow {
            name: 0,
            stamp: 0,
            flags: 0,
            scope: NONE,
        });
        paths.push(PathRow::Ident(n));
        let template = Template {
            nodes: 0,
            node_len: 3,
            pools: 0,
            list_len: 2,
        };
        // The template's nodes: the tuple of the parameter and the body,
        // both variables. `mark_manifests` (R3m) reads them.
        let generic = |head: u32| Node {
            head,
            level: GENERIC,
            a: NONE,
            b: 0,
        };
        let segment = Segment {
            templates: Box::new([template]),
            template_nodes: Box::new([generic(TUPLE | 2 << 8), generic(VAR), generic(VAR)]),
            type_declarations: decls.into(),
            signature: SignaturePools {
                identifiers: identifiers.into(),
                paths: paths.into(),
                ordered_items: items.into(),
                roots: roots.into(),
                ..SignaturePools::default()
            },
            ..Segment::default()
        };
        let mut table = TypeTable::default();
        let count = steps::scope(|| table = TypeTable::from_segment(&segment));
        assert_eq!(count, 5 * u64::from(n) + 1);
        assert_eq!(table.rows.len(), n as usize + 1);
        assert_eq!(table.scoped, 0);
        assert_eq!(
            table.info(5),
            TypeInfo {
                manifest: 5,
                scope: Scope::NONE,
                newtype: NONE,
                arity: 1,
                flags: ABBREV,
                reserved: 0,
            }
        );
        let manifest = table.manifests[5];
        assert_eq!(table.roots[manifest.params as usize], Ty(RELATIVE | 1));
        assert_eq!(manifest.body, Ty(RELATIVE | 2));
        assert_eq!(table.info(0).flags, PRIVATE);
        assert_eq!(table.info(1).flags, ABBREV | DATATYPE);
        assert_eq!(table.info(n), ABSTRACT);
        assert_eq!(table.info(n + 100), ABSTRACT);
    }

    /// A phantom unary abbreviation over an abstract type of the unit
    /// expands to that type (differential seed 2000018).
    #[test]
    fn a_phantom_abbreviation_of_a_compiled_unit_expands() {
        use super::super::differential::{New, Tier, compile};
        let program = compile(
            "type t0\ntype a2<'a> = t0\nexternal v2: a2<'b> = \"v2\"\n".to_string(),
        );
        let mut new = New::convert(&program, Tier::Expand);
        let ty = new.instance(0);
        let node = new.checker.g.nodes[ty.0 as usize];
        let pools = &new.segment.signature;
        let path = pools.paths[node.a as usize];
        let ident = match path {
            PathRow::Ident(ident) => Some(pools.identifiers[ident as usize]),
            _ => None,
        };
        let item = ident.and_then(|ident| pools.ordered_items.get(ident.scope as usize).copied());
        let info = new.checker.types.info(node.a);
        let manifest = (info.manifest != NONE)
            .then(|| new.checker.types.manifests[info.manifest as usize]);
        let slot = new.checker.g.lists[node.b as usize];
        let report = format!(
            "node {node:?} slot0 {slot:?}\npath {path:?}\nident {ident:?}\nitem {item:?}\ninfo {info:?}\n\
             manifest {manifest:?}\nitems {:?}\ndeclarations {:?}",
            pools.ordered_items, new.segment.type_declarations
        );
        let once = new.checker.expand_once(ty, ExpandMode::Safe);
        let head = new.checker.expand_head(ty, ExpandMode::Safe).unwrap();
        assert_ne!(head, ty, "{report}\nexpand_once {once:?}");
        let head = new.checker.g.nodes[head.0 as usize];
        assert_eq!(head.tag(), CONSTR, "{report}");
        assert_eq!(head.arity(), 0, "{report}");
    }

    /// On a compiled program: the paths of the unit's own types carry their
    /// declaration; a predefined type is abstract.
    #[test]
    fn table_from_a_compiled_unit_names_its_declarations() {
        use super::super::differential::{New, Tier, compile};
        let program = compile(
            "type t0\ntype t1<'a>\ntype a0 = int\ntype a1<'a> = ('a, t0)\n\
             type r = {n: int}\n\
             external v: (a0, a1<string>, t1<r>) = \"v\"\n"
                .to_string(),
        );
        let new = New::convert(&program, Tier::Kernel);
        let table = TypeTable::from_segment(&new.segment);
        let pools = &new.segment.signature;
        let mut seen = Vec::new();
        for (index, path) in pools.paths.iter().enumerate() {
            let PathRow::Ident(ident) = *path else { continue };
            let range = pools.strings[pools.identifiers[ident as usize].name as usize];
            let name = &pools.bytes[range.start as usize..(range.start + range.len) as usize];
            let name = std::str::from_utf8(name).unwrap();
            let info = table.info(index as u32);
            let (arity, flags) = (info.arity, info.flags);
            match name {
                "t0" => assert_eq!((arity, flags, info.manifest), (0, 0, NONE)),
                "t1" => assert_eq!((arity, flags, info.manifest), (1, 0, NONE)),
                "a0" => assert_eq!((arity, flags), (0, ABBREV)),
                "a1" => assert_eq!((arity, flags), (1, ABBREV)),
                "r" => assert_eq!((arity, flags), (0, DATATYPE)),
                "int" | "string" => assert_eq!(info, ABSTRACT),
                _ => continue,
            }
            seen.push(name.to_string());
        }
        for name in ["t1", "a0", "a1", "r", "int", "string"] {
            assert!(seen.iter().any(|seen| seen == name), "{name} not in {seen:?}");
        }
        // The value's type names the unit's own types through the unit
        // (`Case.a0`): those rows carry the declaration too.
        let mut through_unit = 0;
        for (index, path) in pools.paths.iter().enumerate() {
            let PathRow::Dot { name, .. } = *path else { continue };
            let range = pools.strings[name as usize];
            let name = &pools.bytes[range.start as usize..(range.start + range.len) as usize];
            let info = table.info(index as u32);
            match name {
                b"a0" | b"a1" => assert_eq!(info.flags, ABBREV),
                b"r" => assert_eq!(info.flags, DATATYPE),
                b"t0" | b"t1" => assert_eq!(info.flags, 0),
                _ => continue,
            }
            through_unit += 1;
        }
        assert!(through_unit >= 4, "{:?}", pools.paths);
        let a1 = pools
            .paths
            .iter()
            .position(|path| match *path {
                PathRow::Ident(ident) => {
                    let range = pools.strings[pools.identifiers[ident as usize].name as usize];
                    &pools.bytes[range.start as usize..(range.start + range.len) as usize] == b"a1"
                }
                _ => false,
            })
            .unwrap();
        let manifest = table.manifests[table.info(a1 as u32).manifest as usize];
        // The parameter and the body are nodes of the item's template.
        assert_ne!(table.roots[manifest.params as usize].0 & RELATIVE, 0);
        assert_ne!(manifest.body.0 & RELATIVE, 0);
    }

    /// The variance of a compiled unit's parameters, as subtyping reads
    /// it (`Variance.get_upper`, compiler/ml/types.ml:125): covariant,
    /// contravariant, invariant and unused, each one byte of
    /// `TypeTable::occurs`; a type of another unit has none.
    #[test]
    fn the_table_keeps_both_upper_bits_of_a_variance() {
        use super::super::differential::{New, Tier, compile};
        let program = compile(
            "type co<'a> = Co('a)
type contra<'a> = Contra('a => int)
             type inv<'a> = Inv('a => 'a)
type unused<'a> = Unused
             external v: (co<int>, contra<int>, inv<int>, unused<int>) = \"v\"
"
                .to_string(),
        );
        let new = New::convert(&program, Tier::Kernel);
        let table = TypeTable::from_segment(&new.segment);
        let pools = &new.segment.signature;
        let mut seen = 0;
        for (index, path) in pools.paths.iter().enumerate() {
            let PathRow::Ident(ident) = *path else { continue };
            let range = pools.strings[pools.identifiers[ident as usize].name as usize];
            let name = &pools.bytes[range.start as usize..(range.start + range.len) as usize];
            let expected = match name {
                b"co" => Some((true, false)),
                b"contra" => Some((false, true)),
                b"inv" => Some((true, true)),
                b"unused" => Some((false, false)),
                b"int" => None,
                _ => continue,
            };
            assert_eq!(table.upper(index as u32, 0), expected, "{}", String::from_utf8_lossy(name));
            assert_eq!(table.may_occur(index as u32, 0), expected != Some((false, false)));
            seen += 1;
        }
        assert_eq!(seen, 5, "{:?}", pools.paths);
        assert_eq!(table.upper(pools.paths.len() as u32 + 7, 0), None);
    }

    #[test]
    fn sizes() {
        let upper = |bits: u8| crate::types::Variance::from_bits(bits).get_upper();
        assert_eq!(
            (upper(MAY_OCCUR), upper(!MAY_OCCUR)),
            ((true, true), (false, false))
        );
        assert_eq!((upper(MAY_POS), upper(MAY_NEG)), ((true, false), (false, true)));
        assert_eq!(std::mem::size_of::<TypeInfo>(), 16);
        // One per nullary constructor expanded under tracing or copied
        // by such an expansion (CHECKER_REWRITE 8.6, decisions 100, 109).
        assert_eq!(std::mem::size_of::<OwnMemo>(), 16);
        assert_eq!(std::mem::size_of::<Manifest>(), 24);
        assert_eq!(std::mem::size_of::<Projected>(), 16);
        assert_eq!(std::mem::size_of::<Projection>(), 16);
        assert_eq!(std::mem::size_of::<Newtype>(), 8);
        assert_eq!(std::mem::size_of::<SimpleMemo>(), 16);
        assert_eq!(std::mem::size_of::<ChainRow>(), 16);
        assert_eq!(std::mem::size_of::<ExpandMode>(), 1);
    }
}
