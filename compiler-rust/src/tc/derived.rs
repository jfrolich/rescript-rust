//! Derived items (`Pstr_derived`; CHECKER_REWRITE.md 10.26): the obligations of
//! an item's plan are established and its bindings get their types, without a
//! body. An obligation that does not hold is [`Stop::General`]: the unit is
//! checked again from its general form, whose syntax says what is wrong.
//!
//! What a plan is stands in `binary_ast/derive/plan.rs`, what today's checker
//! does with one in `types/derived.rs`.

use super::Stop;
use super::decl::{MEMBER_ARGS_SHIFT, MEMBER_RESULT, predefined_index, variable};
use super::expand::ExpandMode;
use super::graph::{ARROW, CONSTR, Graph, NONE, Node, Param, TUPLE, Ty};
use super::members::Chosen;
use super::pattern::{constructor, literal};
use super::scope::{Binder, BinderKind, Key, Namespace, PATTERN, POSITIVE, Resolved, ResolvedKind};
use super::unify::Clash;
use super::walk::typetexp::AnnotState;
use super::walk::{Scheme, UNUSED, Walker, rules};
use crate::binary_ast::derive::plan::{
    Binding, DerivedIdx, LabelUse, NO_VAR, Obligation, ObligationIdx, Owner, Plans, Predef, Site,
    SkeletonIdx, SkeletonNode, Span, TypeSource,
};
use crate::intern::StrIdx;
use crate::parse_arena::{LidentIdx, LocIdx};
use crate::parser::ast::{ExpressionDesc, Loc};
use crate::parser::longident::Longident;

const OPTION: u32 = predefined_index("option");
const RESULT: u32 = predefined_index("result");

/// What an obligation resolved to: 12 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct ObligationRow {
    /// Of a value as `ExprRow::resolved` of an identifier, the member of a label or a
    /// constructor, the type index of a type; [`NONE`] for the others.
    pub resolved: u32,
    /// The instance of a value's type; the record of a label; the result of a
    /// constructor.
    pub ty: Ty,
    /// In [`DerivedRows::types`]: the type of a label, the first argument of a
    /// constructor.
    pub types: u32,
}

const NO_ROW: ObligationRow = ObligationRow {
    resolved: NONE,
    ty: Ty(NONE),
    types: NONE,
};

/// A type a skeleton stands for. `label` is that of the optional parameter it is,
/// as [`Param`] has it, or [`NONE`]. 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Part {
    ty: Ty,
    label: u32,
}

/// What the items of a unit left, by the handles of its plans.
#[derive(Default)]
pub struct DerivedRows {
    /// By `BindingIdx`: the value bound.
    pub bindings: Vec<Binder>,
    /// By `ObligationIdx`.
    pub obligations: Vec<ObligationRow>,
    pub types: Vec<Ty>,
    /// By variable of the binding being checked: its type, `Ty(NONE)` before its
    /// first use.
    vars: Vec<Ty>,
    /// The types of the skeletons being made; what the last ones stand for is on
    /// top, the first of them last.
    stack: Vec<Part>,
    /// The last obligation met: of a unit that stopped, the one that did not hold.
    #[cfg(test)]
    pub last: Option<ObligationIdx>,
}

impl DerivedRows {
    /// Rows for every binding and obligation of the unit. O(them) for its first
    /// item, one allocation a table; O(1) for the others.
    fn begin(&mut self, plans: &Plans) {
        self.bindings.resize(plans.binding_count(), Binder(NONE));
        self.obligations.resize(plans.obligation_count(), NO_ROW);
        #[cfg(test)]
        {
            self.last = None;
        }
    }

    /// Forget the unit. O(1). The pattern names every field.
    pub fn reset(&mut self) {
        let DerivedRows {
            bindings,
            obligations,
            types,
            vars,
            stack,
            #[cfg(test)]
                last: _,
        } = self;
        bindings.clear();
        obligations.clear();
        types.clear();
        vars.clear();
        stack.clear();
    }

    /// The types of the `count` skeletons that `nodes` starts with, on
    /// [`DerivedRows::stack`]. `label` gives an optional parameter's label.
    ///
    /// A node is followed by its children, and nothing says where a skeleton
    /// ends: the first pass counts what is still owed. The second goes
    /// backwards, so that a node finds its children made.
    ///
    /// Cost: 2 steps a node, at most two graph nodes each. No recursion.
    fn skeletons(
        &mut self,
        g: &mut Graph,
        nodes: &[SkeletonNode],
        count: u32,
        mut label: impl FnMut(StrIdx) -> u32,
    ) {
        let mut owed = count;
        let mut len = 0;
        while owed > 0 {
            #[cfg(test)]
            super::steps::tick();
            owed = owed - 1 + children(nodes[len]);
            len += 1;
        }
        for &node in nodes[..len].iter().rev() {
            #[cfg(test)]
            super::steps::tick();
            let made = match node {
                SkeletonNode::Var(slot) => {
                    let var = &mut self.vars[slot as usize];
                    if var.0 == NONE {
                        *var = variable(g);
                    }
                    *var
                }
                // Its parameter is on top.
                SkeletonNode::Optional(name) => {
                    self.stack.last_mut().expect("a parameter follows").label = label(name);
                    continue;
                }
                SkeletonNode::Arrow { params } => self.arrow(g, params),
                SkeletonNode::Named { ty, args } => {
                    let head = self.obligations[ty.index()].resolved;
                    self.apply(g, CONSTR, head, args.into())
                }
                SkeletonNode::Predef { ty, args } => {
                    self.apply(g, CONSTR, predefined(ty), args.into())
                }
                SkeletonNode::Tuple { len } => self.apply(g, TUPLE, NONE, len.into()),
            };
            let label = NONE;
            self.stack.push(Part { ty: made, label });
        }
    }

    /// The `count` parts on top, taken off, as a constructor or a tuple. One graph
    /// node.
    fn apply(&mut self, g: &mut Graph, tag: u32, head: u32, count: u32) -> Ty {
        let b = g.lists.len() as u32;
        if tag == CONSTR {
            // The slot of its abbreviation memo.
            g.lists.push(Ty(NONE));
        }
        for _ in 0..count {
            g.lists.push(self.pop().ty);
        }
        let level = g.level;
        g.push(Node {
            head: tag | count << 8,
            level,
            a: head,
            b,
        })
    }

    /// The `count` parameters and the result on top, taken off, as an arrow. An
    /// optional parameter holds an `option` (`type_option`,
    /// compiler/ml/typecore.ml:3893). One graph node, and one an optional one.
    fn arrow(&mut self, g: &mut Graph, count: u16) -> Ty {
        let b = g.params.len() as u32;
        for _ in 0..count {
            let Part { ty, label } = self.pop();
            let ty = match label {
                NONE => ty,
                _ => constructor(g, OPTION, &[ty]),
            };
            let loc = NONE;
            g.params.push(Param { ty, label, loc });
        }
        let result = self.pop().ty;
        let level = g.level;
        g.push(Node {
            head: ARROW | u32::from(count) << 8,
            level,
            a: result.0,
            b,
        })
    }

    /// The part on top, taken off. O(1).
    fn pop(&mut self) -> Part {
        self.stack.pop().expect("a skeleton has its children")
    }
}

/// How many skeletons follow a node as its children. O(1).
fn children(node: SkeletonNode) -> u32 {
    match node {
        SkeletonNode::Var(_) => 0,
        SkeletonNode::Optional(_) => 1,
        SkeletonNode::Arrow { params } => u32::from(params) + 1,
        SkeletonNode::Named { args, .. } => args.into(),
        SkeletonNode::Tuple { len } => len.into(),
        SkeletonNode::Predef { args, .. } => args.into(),
    }
}

/// O(1).
fn predefined(ty: Predef) -> u32 {
    const STRING: u32 = predefined_index("string");
    const ARRAY: u32 = predefined_index("array");
    const INT: u32 = predefined_index("int");
    const BOOL: u32 = predefined_index("bool");
    match ty {
        Predef::String => STRING,
        Predef::Option => OPTION,
        Predef::Array => ARRAY,
        Predef::Result => RESULT,
        Predef::Int => INT,
        Predef::Bool => BOOL,
    }
}

/// The record whose labels are being established: they are consecutive obligations, all
/// of its labels, in order.
#[derive(Clone, Copy)]
struct Record {
    owner: u32,
    /// The position the next one has.
    next: u32,
    len: u32,
}

/// Every label of the record that ends here was written. O(1).
fn complete(record: Option<Record>) -> Result<(), Stop> {
    match record {
        Some(record) if record.next != record.len => Err(Stop::General),
        _ => Ok(()),
    }
}

/// An obligation that needs a type of another shape.
fn general<T>(_: Clash) -> Result<T, Stop> {
    Err(Stop::General)
}

impl<'a> Walker<'a> {
    /// An item: its obligations in order, then its bindings, generalized, in the
    /// current scope and in `WalkState::exports`.
    ///
    /// Every binding is a function, so it is not expansive (`type_let`,
    /// compiler/ml/typecore.ml:5138-5145). None has a place, and so none has an
    /// unused warning (`check_usage`, compiler/ml/env.ml:1774).
    ///
    /// The attribute of a binding is the derive's `@warning("-32")` and is not read: a
    /// binding of an item is not armed for that warning, and an obligation raises
    /// others only.
    ///
    /// `Stop::General` when an obligation does not hold, whatever error its lookup
    /// left in `WalkState::error`; `Stop::Declined` when one needs what is not
    /// built. The unit is dropped then: nothing is put back here.
    ///
    /// Cost: [`Walker::obligation`] each; for a binding 3 steps (its binder, bound,
    /// its generalization's first node).
    pub fn derived_item(&mut self, idx: DerivedIdx) -> Result<(), Stop> {
        match self.discharge(idx) {
            Err(Stop::Error) => Err(Stop::General),
            answer => answer,
        }
    }

    /// [`Walker::derived_item`], whose lookups can answer `Stop::Error`.
    fn discharge(&mut self, idx: DerivedIdx) -> Result<(), Stop> {
        let arena = self.annot.arena;
        let plans = arena.plans();
        self.w.derived.begin(plans);
        self.annot.st.vars.reset(self.annot.c.g.level);
        let item = plans.item(idx);
        let bindings = plans.bindings(item);
        let base = self.w.values.len();
        self.annot.c.g.begin_def();
        for binding in bindings {
            let ty = self.derived_binding(binding)?;
            self.w.values.push(ty.0);
        }
        self.annot.c.g.end_def();
        for (at, binding) in bindings.iter().enumerate() {
            let ty = Ty(self.w.values[base + at]);
            self.annot.c.generalize(ty);
            let scheme = self.w.schemes.len() as u32;
            self.w.schemes.push(Scheme {
                ty,
                template: UNUSED,
            });
            let key = Key::new(self.name(binding.name), Namespace::Value);
            let scopes = &mut *self.annot.scopes;
            let loc = arena.none_loc().0;
            let binder = scopes.binders.push(key, scheme, loc, BinderKind::Let);
            scopes.bind(binder);
            if self.in_unit() {
                self.export(binder);
            }
            self.w.derived.bindings[item.bindings.start as usize + at] = binder;
        }
        if self.in_unit() {
            self.w.item_ends.push(self.w.exports.len() as u32);
        }
        self.w.values.truncate(base);
        self.set_environment();
        Ok(())
    }

    /// The obligations of a binding, and its type. O(1) and
    /// [`Walker::obligation`] each.
    fn derived_binding(&mut self, binding: &Binding) -> Result<Ty, Stop> {
        let plans = self.annot.arena.plans();
        let vars = &mut self.w.derived.vars;
        vars.clear();
        vars.resize(binding.vars as usize, Ty(NONE));
        let mut record: Option<Record> = None;
        for at in binding.obligations.range() {
            let idx = ObligationIdx(at as u32);
            let obligation = plans.obligation(idx);
            let in_record = matches!(
                obligation,
                Obligation::Label {
                    usage: LabelUse::Construct | LabelUse::Pattern | LabelUse::ConstructInline,
                    ..
                }
            );
            if !in_record {
                complete(record.take())?;
            }
            #[cfg(test)]
            {
                self.w.derived.last = Some(idx);
            }
            let row = self.obligation(binding, idx, obligation, &mut record)?;
            self.w.derived.obligations[at] = row;
        }
        complete(record)?;
        match binding.ty {
            TypeSource::Stated(skeleton) => Ok(self.skeleton(skeleton)),
            TypeSource::ResultOf {
                obligation,
                applied,
            } => self.applied(obligation, applied),
        }
    }

    /// The function that is left of the value of `obligation` once `applied`
    /// arguments are given: it has one parameter more, as its obligation asked. One head
    /// expansion and one node.
    fn applied(&mut self, obligation: ObligationIdx, applied: u32) -> Result<Ty, Stop> {
        let instance = self.w.derived.obligations[obligation.index()].ty;
        let c = &mut *self.annot.c;
        let head = c.expand_head(instance, ExpandMode::Safe).or_else(general)?;
        let node = c.g.nodes[head.0 as usize];
        debug_assert_eq!(node.head, ARROW | (applied + 1) << 8);
        let ty = c.g.params[(node.b + applied) as usize].ty;
        let b = c.g.params.len() as u32;
        c.g.params.push(Param {
            ty,
            label: NONE,
            loc: NONE,
        });
        let level = c.g.level;
        Ok(c.g.push(Node {
            head: ARROW | 1 << 8,
            level,
            a: node.a,
            b,
        }))
    }

    /// The types of the `count` skeletons from `root` on, the first on top of
    /// `DerivedRows::stack`. [`DerivedRows::skeletons`].
    fn skeletons(&mut self, root: SkeletonIdx, count: u32) {
        let annot = &mut self.annot;
        let arena = annot.arena;
        let AnnotState { strs, .. } = &mut *annot.st;
        let names = &mut annot.scopes.names;
        let nodes = arena.plans().skeleton_from(root);
        self.w
            .derived
            .skeletons(&mut annot.c.g, nodes, count, |label| {
                strs.name(arena, names, label).0 << 1 | 1
            });
    }

    /// The type of one skeleton. [`DerivedRows::skeletons`].
    fn skeleton(&mut self, root: SkeletonIdx) -> Ty {
        self.skeletons(root, 1);
        self.w.derived.pop().ty
    }

    /// `left` and `right` are to be one type. One unification.
    fn same(&mut self, left: Ty, right: Ty) -> Result<(), Stop> {
        self.annot.c.unify(left, right).or_else(general)
    }

    /// One obligation: what it resolved to.
    ///
    /// Cost, besides [`DerivedRows::skeletons`]: of a value
    /// `Walker::used_value`, `Walker::use_scheme` and one unification; of a type
    /// `Annot::find_type`; of a label or a constructor its lookup, one instance and
    /// a unification for each of its types; of a literal one unification. No step of
    /// its own.
    fn obligation(
        &mut self,
        binding: &Binding,
        idx: ObligationIdx,
        obligation: Obligation,
        record: &mut Option<Record>,
    ) -> Result<ObligationRow, Stop> {
        let arena = self.annot.arena;
        match obligation {
            Obligation::Value {
                name,
                name_loc,
                skeleton,
                ..
            } => self.value_obligation(name, name_loc, skeleton),
            Obligation::Type {
                name,
                name_loc,
                arity,
                var,
            } => {
                let path = arena.get_longident(name);
                let (_, ty) = self.annot.find_type(path, name_loc.0)?;
                debug_assert_eq!(arity, 0, "a plan names no type with parameters");
                if self.annot.c.types.info(ty).arity != arity {
                    return Err(Stop::General);
                }
                if var != NO_VAR {
                    let g = &mut self.annot.c.g;
                    let slot = &mut self.w.derived.vars[var as usize];
                    if slot.0 == NONE {
                        *slot = variable(g);
                    }
                    let annotated = *slot;
                    let written = constructor(g, ty, &[]);
                    self.same(annotated, written)?;
                }
                Ok(ObligationRow {
                    resolved: ty,
                    ..NO_ROW
                })
            }
            Obligation::Equal { expected, actual } => {
                let expected = self.skeleton(expected);
                let actual = self.skeleton(actual);
                self.same(expected, actual)?;
                Ok(NO_ROW)
            }
            Obligation::Literal { expr, skeleton } => {
                let ExpressionDesc::Pexp_constant(constant) =
                    &arena.get_expanded_expr(expr).pexp_desc
                else {
                    return Err(Stop::General);
                };
                let (ty, _) = literal(arena, *constant).map_err(|_| Stop::General)?;
                let ty = constructor(&mut self.annot.c.g, ty, &[]);
                let expected = self.skeleton(skeleton);
                self.same(ty, expected)?;
                Ok(NO_ROW)
            }
            Obligation::Label {
                name,
                skeleton,
                usage,
            } => self.label_obligation(name, skeleton, usage, record),
            Obligation::Constructor {
                name,
                skeleton,
                of,
                site,
                args,
            } => {
                let (loc, usage) = match site {
                    Site::Construct => (arena.dummy_loc(), POSITIVE),
                    Site::ConstructAt => (arena.plans().constructor_loc(idx), POSITIVE),
                    Site::ConstructNone => (arena.none_loc(), POSITIVE),
                    Site::Pattern => (arena.none_loc(), PATTERN),
                    Site::PatternDummy => (arena.dummy_loc(), PATTERN),
                };
                self.skeletons(skeleton, u32::from(args) + 1);
                let lid = Loc { txt: name, loc };
                self.constructor_obligation(&lid, of, usage, args.into())
            }
            Obligation::NotJsonIdentity {
                declaration,
                position,
            } => self.not_json(binding, declaration, position),
        }
    }

    /// A value, used at the type of `skeleton`. Its instance is the left side, as
    /// for an identifier.
    fn value_obligation(
        &mut self,
        name: LidentIdx,
        loc: LocIdx,
        skeleton: SkeletonIdx,
    ) -> Result<ObligationRow, Stop> {
        let (item, scheme) = self.used_value(name, loc.0, 0)?;
        let rule = self.w.rules.get(scheme as usize).copied().unwrap_or(0);
        let nodes = self.annot.arena.plans().skeleton_from(skeleton);
        // An external that reads its syntax has none here, and an optional
        // parameter of one is a part of its description and no `option`.
        if rule == rules::READS_SYNTAX
            || matches!(nodes.get(1), Some(SkeletonNode::Optional(_))) && self.is_external(item)
        {
            return Err(Stop::General);
        }
        let instance = self.use_scheme(scheme);
        // A value that is applied has its arrow before anything is unified, or
        // inference would have made one (`type_application`,
        // compiler/ml/typecore.ml:4509-4528).
        if let SkeletonNode::Arrow { params } = nodes[0] {
            let c = &mut *self.annot.c;
            let head = c.expand_head(instance, ExpandMode::Safe).or_else(general)?;
            let head = c.g.nodes[head.0 as usize].head;
            if head != ARROW | u32::from(params) << 8 {
                return Err(Stop::General);
            }
        }
        let expected = self.skeleton(skeleton);
        self.same(instance, expected)?;
        Ok(ObligationRow {
            resolved: item.0,
            ty: instance,
            types: NONE,
        })
    }

    /// Whether a value that [`Walker::used_value`] found is an external. O(1).
    fn is_external(&self, item: Resolved) -> bool {
        let scopes = &*self.annot.scopes;
        match item.kind() {
            ResolvedKind::Binder(binder) => {
                scopes.binders.kind[binder.0 as usize] == BinderKind::External
            }
            ResolvedKind::Import(row) => {
                let member = self.annot.st.foreign.values[row as usize].member;
                let (unit, value) = scopes.imported_value(member);
                let segment = &scopes.units[unit as usize].segment;
                segment.signature.values[value as usize].primitive != NONE
            }
            ResolvedKind::Unit(_) => unreachable!("a unit is no value"),
        }
    }

    /// A label: the skeletons are its type and its record.
    fn label_obligation(
        &mut self,
        name: LidentIdx,
        skeleton: SkeletonIdx,
        usage: LabelUse,
        record: &mut Option<Record>,
    ) -> Result<ObligationRow, Stop> {
        let arena = self.annot.arena;
        self.skeletons(skeleton, 2);
        let argument = self.w.derived.pop().ty;
        let whole = self.w.derived.pop().ty;
        let loc = match usage {
            LabelUse::AccessDummy | LabelUse::Update => arena.dummy_loc(),
            LabelUse::Access
            | LabelUse::Construct
            | LabelUse::Pattern
            | LabelUse::ConstructInline => arena.none_loc(),
        };
        let lid = Loc { txt: name, loc };
        let member = match usage {
            LabelUse::Access | LabelUse::AccessDummy | LabelUse::Update => {
                self.accessed(&lid, whole)?.0
            }
            // The labels of an inline record are in no scope: they are found by
            // its type, which the constructor before them gave.
            LabelUse::Pattern | LabelUse::ConstructInline => {
                let member = self.accessed(&lid, whole)?.0;
                self.label_of_record(member, record)?;
                member
            }
            // `disambiguate_record_elem_list` (compiler/ml/typecore.ml:1132) takes
            // these when the first candidate of each name is a label of the one record.
            // The plan has every label of its declaration, in order. In a group without
            // `rec` another declaration before it can have some of them, and more.
            LabelUse::Construct => {
                let chosen = self.first_member(name, Namespace::Label, arena.none_loc())?;
                if self.members_of(chosen.owner).private {
                    return Err(Stop::General);
                }
                let member = self.member(chosen.owner, chosen.position)?;
                self.label_of_record(member, record)?;
                member
            }
        };
        let (own, result) = self.plain_label(member);
        self.same(whole, result)?;
        self.same(own, argument)?;
        let types = self.w.derived.types.len() as u32;
        self.w.derived.types.push(own);
        Ok(ObligationRow {
            resolved: member,
            ty: result,
            types,
        })
    }

    /// `member` is the next label of the record being established, or the first of
    /// one. O(1).
    fn label_of_record(&mut self, member: u32, record: &mut Option<Record>) -> Result<(), Stop> {
        let (owner, position) = self.owner(member);
        let len = self.members_of(owner).len;
        let record = record.get_or_insert(Record {
            owner,
            next: 0,
            len,
        });
        if record.owner != owner || record.next != position {
            return Err(Stop::General);
        }
        record.next += 1;
        Ok(())
    }

    /// The first candidate of a name alone, with its uses: its type and its position
    /// there. When there are several and warning 41 is on, only the general form
    /// says it. `Walker::first`, and one candidate more then.
    fn first_member(
        &mut self,
        name: LidentIdx,
        namespace: Namespace,
        loc: LocIdx,
    ) -> Result<Chosen, Stop> {
        let Longident::Lident(text) = self.annot.arena.get_longident(name) else {
            return Err(Stop::General);
        };
        let key = Key::new(self.name(*text), namespace);
        if self.annot.scopes.warning_sets.on(41) {
            let scopes = &*self.annot.scopes;
            let mut candidates = scopes.candidates_of(None, key);
            if scopes.next_candidate(&mut candidates).is_some()
                && scopes.next_candidate(&mut candidates).is_some()
            {
                return Err(Stop::General);
            }
        }
        self.annot.st.modules.clear();
        self.first(key, None, loc.0, false)
    }

    /// A constructor with `arity` arguments, whose types and result are on
    /// `DerivedRows::stack`. The result is unified first, as in
    /// `type_construct` (compiler/ml/typecore.ml:4720-4740).
    fn constructor_obligation(
        &mut self,
        lid: &Loc<LidentIdx>,
        of: Owner,
        usage: u8,
        arity: usize,
    ) -> Result<ObligationRow, Stop> {
        let bottom = self.w.derived.stack.len() - arity - 1;
        let result = self.w.derived.stack[bottom].ty;
        let member = match of {
            // The skeletons of a declaration's constructors share their result, so
            // one of another type fails below.
            Owner::Option | Owner::Result | Owner::Declared => {
                let chosen = self.first_member(lid.txt, Namespace::Constructor, lid.loc)?;
                let stated = match of {
                    Owner::Option => OPTION,
                    Owner::Result => RESULT,
                    Owner::Declared | Owner::Type => chosen.owner,
                };
                if chosen.owner != stated {
                    return Err(Stop::General);
                }
                self.used_constructor(chosen, usage, lid.loc.0)?
            }
            Owner::Type => self.constructor(lid, result, usage, lid.loc.0)?,
        };
        let flags = self.decls.members[member as usize].flags;
        let (owner, _) = self.owner(member);
        if flags & MEMBER_RESULT != 0
            || (flags >> MEMBER_ARGS_SHIFT) as usize != arity
            || usage == POSITIVE && self.members_of(owner).private
        {
            return Err(Stop::General);
        }
        let base = self.w.values.len();
        let own = self.construct_types(member, Ty(NONE)).or_else(general)?;
        self.same(own, result)?;
        let types = self.w.derived.types.len() as u32;
        for at in 0..arity {
            let own = Ty(self.w.values[base + at]);
            let expected = self.w.derived.pop().ty;
            self.same(own, expected)?;
            self.w.derived.types.push(own);
        }
        self.w.values.truncate(base);
        self.w.derived.stack.truncate(bottom);
        Ok(ObligationRow {
            resolved: member,
            ty: own,
            types,
        })
    }

    /// The part at `position` of the manifest of the type `declaration`, which the
    /// item follows, is not the JSON type, the result of the encoder that the
    /// binding is made of: the general form shares its nodes then (DERIVED_CODECS.md,
    /// "The oracle").
    ///
    /// One expansion, 1 step a position, and 1 a manifest of the two chains
    /// (`Walker::same_type`).
    fn not_json(
        &mut self,
        binding: &Binding,
        declaration: StrIdx,
        position: Span,
    ) -> Result<ObligationRow, Stop> {
        let key = Key::new(self.name(declaration), Namespace::Type);
        let found = self.annot.scopes.find(key).ok_or(Stop::General)?;
        let ResolvedKind::Binder(binder) = found.item.kind() else {
            return Err(Stop::General);
        };
        let ty = self.annot.scopes.binders.payload[binder.0 as usize];
        let c = &mut *self.annot.c;
        if c.types.info(ty).arity != 0 {
            return Err(Stop::General);
        }
        let used = constructor(&mut c.g, ty, &[]);
        let mut part = c.expand_once(used, ExpandMode::Safe).or_else(general)?;
        if part.0 == NONE {
            return Err(Stop::General);
        }
        for &at in self.annot.arena.plans().guard_position(position) {
            #[cfg(test)]
            super::steps::tick();
            let node = self.node_of(part);
            if node.tag() != CONSTR || at >= node.arity() {
                return Err(Stop::General);
            }
            part = self.annot.c.g.lists[(node.b + 1 + at) as usize];
        }
        let TypeSource::ResultOf { obligation, .. } = binding.ty else {
            return Err(Stop::General);
        };
        let encoder = self.w.derived.obligations[obligation.index()].ty;
        let encoder = self.node_of(encoder);
        if encoder.tag() != ARROW {
            return Err(Stop::General);
        }
        let mut json = self.node_of(Ty(encoder.a));
        // The encoder of an optional field gives an `option` of it.
        if json.head == CONSTR | 1 << 8 && json.a == OPTION {
            let inner = self.annot.c.g.lists[json.b as usize + 1];
            json = self.node_of(inner);
        }
        let part = self.node_of(part);
        if part.head != CONSTR || json.head != CONSTR || self.same_type(part.a, json.a) {
            return Err(Stop::General);
        }
        Ok(NO_ROW)
    }
}

#[cfg(test)]
mod tests {
    use super::super::steps;
    use super::*;

    #[test]
    fn sizes() {
        assert_eq!(std::mem::size_of::<ObligationRow>(), 12);
        assert_eq!(std::mem::size_of::<Part>(), 8);
    }

    /// The types of `count` skeletons, the first one first, and the steps taken.
    fn made(nodes: &[SkeletonNode], count: u32, vars: usize) -> (Graph, Vec<Ty>, u64) {
        let mut g = Graph::default();
        let mut rows = DerivedRows::default();
        rows.vars.resize(vars, Ty(NONE));
        let steps = steps::scope(|| rows.skeletons(&mut g, nodes, count, |label| label.raw()));
        let types = rows.stack.iter().rev().map(|part| part.ty).collect();
        (g, types, steps)
    }

    /// `(array<'a>, ~x: 'b=?) => ('a, 'b)`, then `'b`, with a node of the next
    /// skeleton behind them.
    #[test]
    fn a_skeleton_ends_where_its_children_do() {
        use SkeletonNode::*;
        let nodes = [
            Arrow { params: 2 },
            Predef {
                ty: super::Predef::Array,
                args: 1,
            },
            Var(0),
            Optional(StrIdx::from_raw(7)),
            Var(1),
            Tuple { len: 2 },
            Var(0),
            Var(1),
            Var(1),
            Tuple { len: 9 },
        ];
        let (g, types, steps) = made(&nodes, 2, 2);
        assert_eq!(steps, 2 * 9);
        let [arrow, b] = types[..] else {
            panic!("two skeletons")
        };
        let node = |ty: Ty| g.nodes[ty.0 as usize];
        let arrow = node(arrow);
        assert_eq!(arrow.head, ARROW | 2 << 8);
        let params = &g.params[arrow.b as usize..][..2];
        assert_eq!((params[0].label, params[1].label), (NONE, 7));
        let array = node(params[0].ty);
        assert_eq!(
            (array.head, array.a),
            (CONSTR | 1 << 8, predefined(super::Predef::Array))
        );
        let option = node(params[1].ty);
        assert_eq!((option.head, option.a), (CONSTR | 1 << 8, OPTION));
        let tuple = node(Ty(arrow.a));
        assert_eq!(tuple.head, TUPLE | 2 << 8);
        let parts = &g.lists[tuple.b as usize..][..2];
        assert_eq!(parts, [g.lists[array.b as usize + 1], b]);
        assert_eq!(g.lists[option.b as usize + 1], b);
    }

    /// 2 steps a node, as deep as it is and as wide as it is.
    #[test]
    fn a_skeleton_takes_two_steps_a_node() {
        for count in [1_000u16, 10_000] {
            let option = SkeletonNode::Predef {
                ty: Predef::Option,
                args: 1,
            };
            let mut deep = vec![option; count.into()];
            deep.push(SkeletonNode::Var(0));
            let mut wide = vec![SkeletonNode::Tuple { len: count }];
            wide.extend((0..count).map(|at| SkeletonNode::Var(at.into())));
            for nodes in [deep, wide] {
                let (_, types, steps) = made(&nodes, 1, count.into());
                assert_eq!(types.len(), 1);
                assert_eq!(steps, 2 * nodes.len() as u64);
            }
        }
    }
}
