//! Every match today's checker looks at, looked at by `tc::exhaust` too, over
//! a pool filled from the typed patterns (CHECKER_REWRITE.md 10.22, R5b-4):
//! the warnings, their places and the verdict are compared.

use super::*;
use crate::tc::Stop;
use crate::tc::exhaust::check::{Exhaust, Found, Host, Literal, On, Runtime};
use crate::tc::exhaust::matrix::{Node, RowIs, Tag, Types};
use crate::tc::exhaust::{Case as NewCase, Partial as NewPartial, print};
use crate::tc::graph::{NONE, Ty};
use crate::tc::pattern::*;
use crate::types::decl::{ConstructorDescription, ConstructorKind, LabelDescription};
use crate::types::parmatch::{ParmatchWarning, Partiality};
use crate::types::variant_runtime::{ConstructorCase, LiteralTag};
use std::cell::RefCell;
use std::collections::BTreeMap;

/// What the comparisons said since [`take`].
#[derive(Default, Debug)]
pub(crate) struct Counts {
    pub partial: u32,
    pub unused: u32,
    pub cases: u32,
    pub closed: u32,
    pub warnings: BTreeMap<&'static str, u32>,
    pub different: Vec<String>,
    /// The warnings of today's checker, in order.
    pub said: Vec<(LocIdx, Says)>,
}

thread_local! {
    static ON: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static COUNTS: RefCell<Counts> = RefCell::default();
    /// The warnings of today's `Parmatch` since a check began.
    static TODAY: RefCell<Vec<(LocIdx, ParmatchWarning)>> = const { RefCell::new(Vec::new()) };
    static CHECKS: RefCell<Exhaust> = RefCell::default();
}

pub(crate) fn switch(on: bool) {
    ON.set(on);
}

/// The differences since the last call are those of unit `name`.
pub(crate) fn name_differences(name: &str) {
    COUNTS.with_borrow_mut(|counts| {
        for text in counts
            .different
            .iter_mut()
            .rev()
            .take_while(|text| !text.starts_with("in "))
        {
            *text = format!("in {name}, {text}");
        }
    });
}

pub(crate) fn take() -> Counts {
    COUNTS.take()
}

pub(crate) fn is_on() -> bool {
    ON.get()
}

pub(super) fn record(loc: LocIdx, warning: &ParmatchWarning) {
    if is_on() {
        TODAY.with_borrow_mut(|today| today.push((loc, warning.clone())));
    }
}

/// A warning, with the name of the type of warning 4.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Says {
    Fragile(String),
    Of(Found),
}

struct Owner {
    path: Path,
    /// By position.
    constructors: Vec<Arc<ConstructorDescription>>,
    runtime: Vec<ConstructorCase>,
}

pub(super) struct Shadow<'t, 'c> {
    tctx: &'t mut TypeCheckContext<'c>,
    env: &'t Env,
    level: i32,
    expected: TypeExprRef,
    pats: Pats,
    /// By `Pat::ty`.
    types: Vec<(TypeExprRef, EnvRef)>,
    /// By member: the constructor with its declaration and position, or the
    /// label.
    constructors: Vec<(Arc<ConstructorDescription>, u32, u32)>,
    labels: Vec<Arc<LabelDescription>>,
    owners: Vec<Owner>,
    texts: Vec<String>,
    binders: Vec<Ident>,
    absent: Vec<bool>,
    found: Vec<(LocIdx, Says)>,
    closed: u32,
    /// The pattern is one `partial_pred` typed: its types are undone.
    again: bool,
}

impl<'t, 'c> Shadow<'t, 'c> {
    fn new(
        tctx: &'t mut TypeCheckContext<'c>,
        env: &'t Env,
        level: i32,
        expected: TypeExprRef,
    ) -> Self {
        let mut shadow = Shadow {
            tctx,
            env,
            level,
            expected,
            pats: Pats::default(),
            types: Vec::new(),
            constructors: Vec::new(),
            labels: Vec::new(),
            owners: Vec::new(),
            texts: Vec::new(),
            binders: Vec::new(),
            absent: Vec::new(),
            found: Vec::new(),
            closed: 0,
            again: false,
        };
        let bool = shadow.tctx.type_ctx.predef_bool();
        shadow.owner(bool, env);
        shadow
    }

    fn intern(&mut self, text: &str) -> u32 {
        if let Some(at) = self.texts.iter().position(|other| other == text) {
            return at as u32;
        }
        self.texts.push(text.to_owned());
        self.texts.len() as u32 - 1
    }

    /// The declaration of an ordinary constructor's type.
    fn owner(&mut self, ty: TypeExprRef, env: &Env) -> u32 {
        let ctx = self.tctx.type_ctx;
        let path = pm_type_path(ctx, env, ty);
        if let Some(at) = self.owners.iter().position(|owner| owner.path.same(&path)) {
            return at as u32;
        }
        let ty = crate::types::ctype::expand_head(ctx, env, ty);
        let all = pm_variant_constructors(ctx, env, &mut self.tctx.persistent_env, ty);
        let runtime = all.iter().map(|cd| match cd.cstr_kind {
            ConstructorKind::Ordinary(reference) => reference.representation(ctx),
            ConstructorKind::Extension(_) => unreachable!("an ordinary constructor"),
        });
        let runtime = runtime.collect();
        self.owners.push(Owner {
            path,
            constructors: all.into_iter().map(Arc::new).collect(),
            runtime,
        });
        self.owners.len() as u32 - 1
    }

    fn owner_of_layout(
        &self,
        reference: crate::types::variant_runtime::ConstructorReference,
    ) -> Option<u32> {
        let owner = self.owners.iter().position(|owner| {
            owner.constructors.iter().any(|cd| {
                matches!(&cd.cstr_kind, ConstructorKind::Ordinary(other) if other.variant == reference.variant)
            })
        });
        owner.map(|owner| owner as u32)
    }

    fn constructor_member(
        &mut self,
        cd: &Arc<ConstructorDescription>,
        ty: TypeExprRef,
        env: EnvRef,
    ) -> u32 {
        let (owner, position) = match &cd.cstr_kind {
            // Typed again, its types are undone; its layout is not.
            ConstructorKind::Ordinary(reference)
                if self.again
                    && let Some(owner) = self.owner_of_layout(*reference) =>
            {
                (owner, reference.position as u32)
            }
            ConstructorKind::Ordinary(_) => {
                let env = pm_pattern_env(self.tctx.type_ctx, env);
                let owner = self.owner(if self.again { cd.cstr_res } else { ty }, &env);
                let names = &self.owners[owner as usize].constructors;
                let position = names
                    .iter()
                    .position(|other| other.cstr_name == cd.cstr_name);
                (owner, position.expect("a constructor of its type") as u32)
            }
            ConstructorKind::Extension(path) => {
                let same = self.constructors.iter().find(|other| {
                    matches!(&other.0.cstr_kind, ConstructorKind::Extension(other) if other.same(path))
                });
                (
                    NONE - 1,
                    same.map_or(self.constructors.len() as u32, |same| same.2),
                )
            }
        };
        let known = self
            .constructors
            .iter()
            .position(|other| other.1 == owner && other.2 == position);
        known.unwrap_or_else(|| {
            self.constructors.push((Arc::clone(cd), owner, position));
            self.constructors.len() - 1
        }) as u32
    }

    fn label_member(&mut self, label: &Arc<LabelDescription>) -> u32 {
        let known = self.labels.iter().position(|other| {
            other.lbl_pos == label.lbl_pos
                && other.lbl_name == label.lbl_name
                && other.lbl_all == label.lbl_all
        });
        known.unwrap_or_else(|| {
            self.labels.push(Arc::clone(label));
            self.labels.len() - 1
        }) as u32
    }

    fn constant(&mut self, constant: &Constant) -> u32 {
        let constant = match constant {
            Constant::Int(value) => PatConstant::Int(*value as i32),
            Constant::Char(value) => PatConstant::Char(*value),
            Constant::String(text) => PatConstant::String(self.intern(text)),
            Constant::Float(text) => PatConstant::Float(self.intern(text)),
            Constant::BigInt(positive, digits) => {
                let sign = if *positive { "" } else { "-" };
                PatConstant::Bigint(self.intern(&format!("{sign}{digits}")))
            }
        };
        self.pats.constants.push(constant);
        self.pats.constants.len() as u32 - 1
    }

    fn list(&mut self, words: &[u32]) -> u32 {
        let first = self.pats.lists.len() as u32;
        self.pats.lists.extend_from_slice(words);
        first
    }

    /// The row of a typed pattern of `ta`, its children before it.
    fn pattern(&mut self, ta: &TypedArena, pat: &Pattern) -> u32 {
        let (mut kind, mut flags, mut len, mut a, mut first) = (PatKind::Any, 0, 0, NONE, NONE);
        let mut absent = false;
        match &pat.pat_desc {
            PatternDesc::Tpat_any => {}
            PatternDesc::Tpat_var(_, name) if name.txt == "*extension*" => flags = EXTENSION,
            PatternDesc::Tpat_var(ident, _) => (kind, a) = (PatKind::Var, self.binder(*ident)),
            PatternDesc::Tpat_alias(inner, ident, _) => {
                let inner = self.pattern(ta, ta.pattern(*inner));
                (kind, a, first) = (PatKind::Alias, self.binder(*ident), inner);
            }
            PatternDesc::Tpat_constant(constant) => {
                (kind, a) = (PatKind::Constant, self.constant(constant))
            }
            PatternDesc::Tpat_interval(lo, hi) => {
                a = self.constant(&lo.constant());
                (kind, first) = (PatKind::Interval, self.constant(&hi.constant()));
            }
            PatternDesc::Tpat_tuple(parts) | PatternDesc::Tpat_array(parts) => {
                kind = if matches!(pat.pat_desc, PatternDesc::Tpat_tuple(_)) {
                    PatKind::Tuple
                } else {
                    PatKind::Array
                };
                let parts: Vec<u32> = ta
                    .patterns(*parts)
                    .map(|part| self.pattern(ta, part))
                    .collect();
                (len, first) = (parts.len(), self.list(&parts));
            }
            PatternDesc::Tpat_construct(lid, cd, parts) => {
                let parts: Vec<u32> = ta
                    .patterns(*parts)
                    .map(|part| self.pattern(ta, part))
                    .collect();
                (kind, len, first) = (PatKind::Construct, parts.len(), self.list(&parts));
                a = self.constructor_member(cd, pat.pat_type, pat.pat_env);
                if matches!(cd.cstr_kind, ConstructorKind::Extension(_)) {
                    flags = EXTENSION;
                }
                if pm_is_predef_some_lid(self.tctx.arena, lid.txt) {
                    flags |= IMPLICIT_OPTION;
                }
            }
            PatternDesc::Tpat_variant(name, part, _) => {
                let parts: Vec<u32> = part
                    .iter()
                    .map(|part| self.pattern(ta, ta.pattern(*part)))
                    .collect();
                (kind, len, first) = (PatKind::Variant, parts.len(), self.list(&parts));
                a = self.intern(name);
                if !self.again {
                    let env = pm_pattern_env(self.tctx.type_ctx, pat.pat_env);
                    let row = pm_row_of(self.tctx.type_ctx, &env, pat.pat_type);
                    absent = matches!(
                        crate::types::btype::row_field(self.tctx.type_ctx, name, &row),
                        RowField::Rabsent
                    );
                }
            }
            PatternDesc::Tpat_record(fields, _, rest) => {
                let mut words = Vec::new();
                for (_, label, part, optional) in fields {
                    let part = self.pattern(ta, ta.pattern(*part));
                    let member = self.label_member(label);
                    words.extend([member | if *optional { FIELD_OPTIONAL } else { 0 }, part]);
                }
                if let Some(rest) = rest {
                    flags = REST;
                    words.push(self.binder(rest.rest_ident));
                }
                (kind, len, first) = (PatKind::Record, fields.len(), self.list(&words));
            }
            PatternDesc::Tpat_dict(entries) => {
                let mut words = Vec::new();
                for entry in entries {
                    let part = self.pattern(ta, ta.pattern(entry.tdp_pattern));
                    words.extend([
                        self.intern(&entry.tdp_key.txt),
                        u32::from(entry.tdp_optional),
                        part,
                    ]);
                }
                (kind, len, first) = (PatKind::Dict, entries.len(), self.list(&words));
            }
            PatternDesc::Tpat_or(left, right, _) => {
                let parts = [
                    self.pattern(ta, ta.pattern(*left)),
                    self.pattern(ta, ta.pattern(*right)),
                ];
                (kind, len, first) = (PatKind::Or, 2, self.list(&parts));
            }
        }
        if pattern_from_variant_spread_attr(self.tctx.arena, ta.pat_attributes(pat)) {
            flags |= FROM_SPREAD;
        }
        self.types.push((pat.pat_type, pat.pat_env));
        let ty = Ty(self.types.len() as u32 - 1);
        self.absent.resize(self.pats.rows.len(), false);
        self.absent.push(absent);
        self.pats.push(
            Pat {
                kind,
                flags,
                len: len as u16,
                a,
                first,
                ty,
            },
            pat.pat_loc.0,
        )
    }

    fn binder(&mut self, ident: Ident) -> u32 {
        // Its place in the order of stamps is asked for by the names of
        // warning 57 only: `cases` sorts them.
        let known = self.binders.iter().position(|other| *other == ident);
        known.unwrap_or_else(|| {
            self.binders.push(ident);
            self.binders.len() - 1
        }) as u32
    }

    /// A row of the pool as a typed pattern of `out`.
    fn typed(&mut self, out: &mut TypedArena, at: u32) -> Pattern {
        let row = self.pats.rows[at as usize];
        let (ty, env) = match self.types.get(row.ty.0 as usize) {
            Some(known) => *known,
            None => (self.expected, self.tctx.type_ctx.store_typed_env(self.env)),
        };
        let loc = LocIdx(self.pats.locs[at as usize]);
        let (from, to, step) = self.pats.parts(row);
        let parts: Vec<u32> = (from..to)
            .step_by(step as usize)
            .map(|at| self.pats.lists[at as usize])
            .collect();
        let parts: Vec<_> = parts
            .into_iter()
            .map(|part| {
                let part = self.typed(out, part);
                out.push_pattern(part)
            })
            .collect();
        let lid = |shadow: &Self| {
            Located::new(
                shadow.tctx.arena.push_typecheck_lident("?temp?"),
                LocIdx::none(),
            )
        };
        let constant = |shadow: &Self, at: u32| match shadow.pats.constants[at as usize] {
            PatConstant::Int(value) => Constant::Int(i64::from(value)),
            PatConstant::Char(value) => Constant::Char(value),
            PatConstant::String(text) => Constant::String(shadow.texts[text as usize].clone()),
            PatConstant::Float(text) => Constant::Float(shadow.texts[text as usize].clone()),
            PatConstant::Bigint(text) => {
                let text = &shadow.texts[text as usize];
                let digits = text.strip_prefix('-');
                Constant::BigInt(digits.is_none(), digits.unwrap_or(text).to_owned())
            }
        };
        let desc = match row.kind {
            PatKind::Any if row.flags & EXTENSION != 0 => {
                let ident = self.tctx.type_ctx.create_ident("*extension*");
                PatternDesc::Tpat_var(ident, Located::new("*extension*".to_owned(), loc))
            }
            PatKind::Any | PatKind::Var => PatternDesc::Tpat_any,
            PatKind::Alias => return self.typed(out, row.first),
            PatKind::Constant => PatternDesc::Tpat_constant(constant(self, row.a)),
            PatKind::Interval => {
                let bound = |shadow: &Self, at| {
                    crate::types::typedtree::IntervalBound::from_constant(constant(shadow, at))
                };
                PatternDesc::Tpat_interval(bound(self, row.a), bound(self, row.first))
            }
            PatKind::Tuple => PatternDesc::Tpat_tuple(out.push_pattern_list(&parts)),
            PatKind::Array => PatternDesc::Tpat_array(out.push_pattern_list(&parts)),
            PatKind::Construct => {
                let cd = Arc::clone(&self.constructors[row.a as usize].0);
                PatternDesc::Tpat_construct(lid(self), cd, out.push_pattern_list(&parts))
            }
            PatKind::Variant => {
                let name = self.tag_name(row.a).to_owned();
                PatternDesc::Tpat_variant(
                    name,
                    parts.first().copied(),
                    crate::types::typedtree::RowDescRef(0),
                )
            }
            PatKind::Record => {
                let fields = parts.iter().enumerate().map(|(field, part)| {
                    let word = self.pats.lists[row.first as usize + 2 * field];
                    let label = Arc::clone(&self.labels[(word & !FIELD_OPTIONAL) as usize]);
                    (lid(self), label, *part, word & FIELD_OPTIONAL != 0)
                });
                PatternDesc::Tpat_record(
                    fields.collect(),
                    crate::parser::ast::ClosedFlag::Open,
                    None,
                )
            }
            PatKind::Dict => {
                let entries = parts.iter().enumerate().map(|(entry, part)| {
                    let at = row.first as usize + 3 * entry;
                    crate::types::typedtree::DictPatternEntry {
                        tdp_key: Located::new(
                            self.texts[self.pats.lists[at] as usize].clone(),
                            LocIdx::none(),
                        ),
                        tdp_pattern: *part,
                        tdp_optional: self.pats.lists[at + 1] != 0,
                    }
                });
                PatternDesc::Tpat_dict(entries.collect())
            }
            PatKind::Or => PatternDesc::Tpat_or(parts[0], parts[1], None),
        };
        Pattern::new(desc, loc, ty, env)
    }

    fn cases(
        &mut self,
        ta: &TypedArena,
        cases: impl Iterator<Item = (TPatIdx, bool, Option<Vec<Ident>>)>,
    ) -> Vec<NewCase> {
        let mut out = Vec::new();
        for (lhs, guarded, used) in cases {
            let pattern = ta.pattern(lhs);
            // Binders in the order of the stamps, as the walk makes them.
            let mut idents = Vec::new();
            bound_idents(ta, pattern, &mut idents);
            idents.sort();
            idents.dedup();
            for ident in &idents {
                self.binder(*ident);
            }
            let pat = self.pattern(ta, pattern);
            let mut guard = NONE;
            if guarded {
                let used: Vec<u32> = idents
                    .iter()
                    .filter(|ident| used.as_ref().is_some_and(|used| used.contains(ident)))
                    .map(|ident| self.binder(*ident))
                    .collect();
                guard = self.list(&[used.len() as u32]);
                self.list(&used);
            }
            out.push(NewCase {
                pat,
                guard,
                loc: pattern.pat_loc.0,
            });
        }
        out
    }
}

fn bound_idents(ta: &TypedArena, pat: &Pattern, out: &mut Vec<Ident>) {
    match &pat.pat_desc {
        PatternDesc::Tpat_var(ident, _) => out.push(*ident),
        PatternDesc::Tpat_alias(_, ident, _) => out.push(*ident),
        PatternDesc::Tpat_record(_, _, Some(rest)) => out.push(rest.rest_ident),
        _ => {}
    }
    for part in crate::types::parmatch::pattern_children(ta, pat) {
        bound_idents(ta, part, out);
    }
}

impl Types for Shadow<'_, '_> {
    fn constructors(&self, owner: u32) -> u32 {
        self.owners[owner as usize].constructors.len() as u32
    }

    fn arity(&self, owner: u32, position: u32) -> u32 {
        self.owners[owner as usize].constructors[position as usize].cstr_arity as u32
    }

    fn row(&mut self, node: Node, out: &mut Vec<Tag>) -> RowIs {
        let (ty, env) = self.types[self.pats.rows[node.source as usize].ty.0 as usize];
        let ctx = self.tctx.type_ctx;
        let env = pm_pattern_env(ctx, env);
        let row = pm_row_of(ctx, &env, ty);
        for (name, field) in row.row_fields.iter() {
            let number = self.intern(name.as_str());
            let (constant, unmatched, absent) =
                match crate::types::btype::row_field_repr(ctx, field) {
                    RowField::Rabsent => (true, false, true),
                    RowField::Rpresent(ty) => (ty.is_none(), false, false),
                    RowField::Reither {
                        constant, matched, ..
                    } => (constant, !matched, false),
                };
            out.push(Tag {
                number,
                constant,
                unmatched,
                absent,
            });
        }
        RowIs {
            closed: row.row_closed,
            fixed: crate::types::btype::row_fixed(ctx, &row),
        }
    }

    fn close(&mut self, node: Node) {
        let at = node.source as usize;
        let ty = self.types[self.pats.rows[at].ty.0 as usize].0;
        self.closed += 1;
        pressure_matrix_close_variant_type(self.tctx, self.env, ty);
    }
}

impl Host for Shadow<'_, '_> {
    fn pats(&self) -> &Pats {
        &self.pats
    }
    fn pats_mut(&mut self) -> &mut Pats {
        &mut self.pats
    }
    fn text(&self, text: u32) -> &str {
        &self.texts[text as usize]
    }
    fn add_text(&mut self, text: &str) -> u32 {
        self.intern(text)
    }
    fn is_ghost(&self, loc: u32) -> bool {
        self.tctx.arena.loc_ghost(LocIdx(loc))
    }
    fn constructor(&mut self, member: u32) -> (u32, u32) {
        let (_, owner, position) = self.constructors[member as usize];
        (owner, position)
    }
    fn member(&mut self, owner: u32, position: u32) -> u32 {
        let known = self
            .constructors
            .iter()
            .position(|other| other.1 == owner && other.2 == position);
        known.unwrap_or_else(|| {
            let cd = Arc::clone(&self.owners[owner as usize].constructors[position as usize]);
            self.constructors.push((cd, owner, position));
            self.constructors.len() - 1
        }) as u32
    }
    fn label(&self, member: u32) -> (u32, u32) {
        let label = &self.labels[member as usize];
        let all = self
            .tctx
            .type_ctx
            .label_all(label.lbl_all)
            .expect("the labels of a type");
        (label.lbl_pos as u32, all.len() as u32)
    }
    fn label_like(&mut self, member: u32, position: u32) -> u32 {
        let like = &self.labels[member as usize];
        if like.lbl_pos as u32 == position {
            return member;
        }
        let all = self
            .tctx
            .type_ctx
            .label_all(like.lbl_all)
            .expect("the labels of a type");
        let label = Arc::new(all[position as usize].clone());
        self.label_member(&label)
    }
    fn is_optional(&self, member: u32) -> bool {
        self.labels[member as usize].lbl_optional
    }
    fn label_name(&self, member: u32) -> &str {
        self.labels[member as usize].lbl_name.as_str()
    }
    fn constructor_name(&self, member: u32) -> &str {
        &self.constructors[member as usize].0.cstr_name
    }
    fn constructor_at(&self, owner: u32, position: u32) -> &str {
        &self.owners[owner as usize].constructors[position as usize].cstr_name
    }
    fn tag_name(&self, tag: u32) -> &str {
        if tag == crate::tc::exhaust::matrix::SOME_OTHER_TAG {
            return crate::types::parmatch::SOME_OTHER_TAG;
        }
        &self.texts[tag as usize]
    }
    fn binder_name(&self, binder: u32) -> &str {
        self.binders[binder as usize].name()
    }
    fn is_absent(&self, pat: u32) -> bool {
        self.absent[pat as usize]
    }
    fn is_untagged(&self, owner: u32) -> bool {
        self.owners[owner as usize].runtime.iter().any(|case| {
            matches!(
                case,
                ConstructorCase::Block(crate::types::VariantBlock::Untagged { .. })
            )
        })
    }
    fn runtime(&self, owner: u32, position: u32) -> Runtime<'_> {
        use crate::types::predef;
        let Owner { path, runtime, .. } = &self.owners[owner as usize];
        if path.same(&predef::path_bool()) {
            return Runtime::Constant(Literal::Bool(position == 1));
        }
        if [
            predef::path_unit(),
            predef::path_list(),
            predef::path_option(),
        ]
        .iter()
        .any(|other| path.same(other))
        {
            return Runtime::Tagged;
        }
        match &runtime[position as usize] {
            ConstructorCase::Constant(tag) => Runtime::Constant(match &tag.literal {
                LiteralTag::String(text) => Literal::String(text),
                LiteralTag::Int(value) => Literal::Int(*value),
                LiteralTag::Float(text) => Literal::Float(text),
                LiteralTag::BigInt(text) => Literal::Bigint(text),
                LiteralTag::Bool(value) => Literal::Bool(*value),
                LiteralTag::Null => Literal::Null,
                LiteralTag::Undefined => Literal::Undefined,
            }),
            ConstructorCase::Block(crate::types::VariantBlock::Untagged { .. }) => {
                Runtime::Untagged
            }
            ConstructorCase::Block(crate::types::VariantBlock::Tagged(_)) => Runtime::Tagged,
        }
    }
    fn holds_bool(&mut self, owner: u32, position: u32) -> bool {
        let constructor = &self.owners[owner as usize].constructors[position as usize];
        let &[argument] = constructor.cstr_args.as_slice() else {
            return false;
        };
        let ctx = self.tctx.type_ctx;
        let argument = ctx.repr(crate::types::ctype::expand_head(ctx, self.env, argument));
        let bool = crate::types::predef::path_bool();
        matches!(&*ctx.get_desc(argument), TypeDesc::Tconstr { path, .. } if path.same(&bool))
    }
    fn bool_owner(&self) -> u32 {
        0
    }
    fn is_extendable(&self, owner: u32) -> bool {
        extendable_fragile_match_path(&self.owners[owner as usize].path)
    }
    fn is_on(&self, warning: On) -> bool {
        let none = String::new;
        self.tctx.warning_config.is_active(&match warning {
            On::Fragile => Warning::FragileMatch { typ: none() },
            On::Partial => Warning::PartialMatch { example: none() },
            On::UnusedMatch => Warning::UnusedMatch { reason: none() },
            On::UnusedPattern => Warning::UnusedPat { reason: none() },
            On::AllGuarded => Warning::AllClausesGuarded,
            On::Unreachable => Warning::UnreachableCase,
            On::Ambiguous => Warning::AmbiguousPattern { vars: Vec::new() },
        })
    }
    /// The types compared have a path of their own.
    fn binder_count(&self) -> u32 {
        0
    }
    fn warn(&mut self, loc: u32, found: Found) {
        let says = match found {
            Found::Fragile(owner, _) => Says::Fragile(self.owners[owner as usize].path.name()),
            other => Says::Of(other),
        };
        self.found.push((LocIdx(loc), says));
    }
    fn possible(
        &mut self,
        pat: u32,
        explode: u32,
        mode: PossibleMode,
    ) -> Result<Option<u32>, Stop> {
        let mode = match mode {
            PossibleMode::Normal => PatternMode::Normal,
            PossibleMode::SplitOr => PatternMode::SplitOr,
        };
        let mut out = std::mem::take(&mut self.tctx.typed);
        let typed = self.typed(&mut out, pat);
        self.tctx.typed = out;
        let options = PatternOptions {
            mode,
            allow_existentials: true,
            level: self.level,
        };
        let expected = self.expected;
        let loc = (mode == PatternMode::SplitOr).then(|| LocIdx(self.pats.locs[pat as usize]));
        let again = partial_pred(
            self.tctx,
            self.env,
            options,
            explode as i32,
            expected,
            &typed,
            loc,
        )
        .expect("no package type in error");
        Ok(again.map(|again| {
            let ta = std::mem::take(&mut self.tctx.typed);
            self.again = true;
            let at = self.pattern(&ta, &again);
            self.again = false;
            self.tctx.typed = ta;
            at
        }))
    }
    fn print(&mut self, pat: u32) -> String {
        print::print(self, self.tctx.arena, pat)
    }
}

/// What today's check gave, in the new one's words.
fn today() -> Vec<(LocIdx, Says)> {
    let new = |warning| {
        Says::Of(match warning {
            ParmatchWarning::AllClausesGuarded => Found::AllGuarded,
            ParmatchWarning::PartialMatch(text) => Found::Partial(text),
            ParmatchWarning::FragileMatch(name) => return Says::Fragile(name),
            ParmatchWarning::UnusedMatch(why) => Found::UnusedMatch(why),
            ParmatchWarning::UnusedPat(why) => Found::UnusedPattern(why),
            ParmatchWarning::UnreachableCase => Found::Unreachable,
            ParmatchWarning::AmbiguousPattern(names) => Found::Ambiguous(names),
        })
    };
    let said: Vec<_> = TODAY.with_borrow_mut(|today| {
        today
            .drain(..)
            .map(|(loc, warning)| (loc, new(warning)))
            .collect()
    });
    COUNTS.with_borrow_mut(|counts| counts.said.extend(said.iter().cloned()));
    said
}

fn compare<T: PartialEq + std::fmt::Debug>(what: &str, new: T, old: T) {
    if new != old {
        let text = format!("{what}\n    new   {new:?}\n    today {old:?}");
        COUNTS.with_borrow_mut(|counts| counts.different.push(text));
    }
}

fn count(found: &[(LocIdx, Says)]) {
    COUNTS.with_borrow_mut(|counts| {
        for (_, found) in found {
            let name = match found {
                Says::Fragile(_) | Says::Of(Found::Fragile(..)) => "4",
                Says::Of(Found::Partial(_)) => "8",
                Says::Of(Found::UnusedMatch(_)) => "11",
                Says::Of(Found::UnusedPattern(_)) => "12",
                Says::Of(Found::AllGuarded) => "25",
                Says::Of(Found::Unreachable) => "56",
                Says::Of(Found::Ambiguous(_)) => "57",
            };
            *counts.warnings.entry(name).or_default() += 1;
        }
    });
}

/// The new `check_partial`, before today's runs.
pub(super) fn partial(
    tctx: &mut TypeCheckContext<'_>,
    env: &Env,
    level: i32,
    hint: Option<&str>,
    expected: TypeExprRef,
    loc: LocIdx,
    cases: &[PatCase],
) -> Option<(NewPartial, Vec<(LocIdx, Says)>)> {
    if !is_on() {
        return None;
    }
    TODAY.take();
    let ta = std::mem::take(&mut tctx.typed);
    let mut shadow = Shadow::new(tctx, env, level, expected);
    let new = shadow.cases(&ta, cases.iter().map(|case| (case.lhs, case.guarded, None)));
    let answer = CHECKS.with_borrow_mut(|checks| checks.partial(&mut shadow, loc.0, &new, hint));
    let found = shadow.found;
    tctx.typed = ta;
    Some((answer.expect("nothing declines"), found))
}

pub(super) fn after_partial(
    new: Option<(NewPartial, Vec<(LocIdx, Says)>)>,
    cases: usize,
    today_says: &Partiality,
) {
    let Some(new) = new else { return };
    let old = match today_says {
        Partiality::Partial => NewPartial::Partial,
        Partiality::Total => NewPartial::Total,
    };
    count(&new.1);
    COUNTS.with_borrow_mut(|counts| {
        counts.partial += 1;
        counts.cases += cases as u32;
    });
    compare("partial", new, (old, today()));
}

/// The new `check_unused` and `check_ambiguous_bindings`.
pub(super) fn unused(
    tctx: &mut TypeCheckContext<'_>,
    env: &Env,
    level: i32,
    expected: TypeExprRef,
    cases: &[UnusedCheckCase],
    ambiguous: bool,
) -> Option<Vec<(LocIdx, Says)>> {
    if !is_on() {
        return None;
    }
    TODAY.take();
    let ta = std::mem::take(&mut tctx.typed);
    let mut shadow = Shadow::new(tctx, env, level, expected);
    let new = shadow.cases(
        &ta,
        cases.iter().map(|case| {
            (
                case.lhs,
                case.guarded,
                case.guard_idents
                    .as_ref()
                    .map(|used| used.iter().copied().collect()),
            )
        }),
    );
    CHECKS.with_borrow_mut(|checks| {
        checks.unused(&mut shadow, &new).expect("nothing declines");
        if ambiguous {
            checks.ambiguous(&mut shadow, &new);
        }
    });
    let found = shadow.found;
    tctx.typed = ta;
    Some(found)
}

pub(super) fn after_unused(new: Option<Vec<(LocIdx, Says)>>) {
    let Some(new) = new else { return };
    count(&new);
    COUNTS.with_borrow_mut(|counts| counts.unused += 1);
    compare("unused", new, today());
}

/// The tags of the patterns, and what the new `close_variants` made of their
/// rows.
pub(super) struct Closing {
    tags: Vec<(TypeExprRef, EnvRef)>,
    new: Vec<String>,
}

/// The new `close_variants`, undone again.
pub(super) fn closing(
    tctx: &mut TypeCheckContext<'_>,
    env: &Env,
    patterns: &[&Pattern],
) -> Option<Closing> {
    if !is_on() {
        return None;
    }
    let types = tctx.type_ctx.snapshot_type_state();
    let pairs = tctx.unify_state.snapshot_backtrack_state();
    let mut ta = std::mem::take(&mut tctx.typed);
    let patterns: Vec<TPatIdx> = patterns
        .iter()
        .map(|pattern| ta.push_pattern((*pattern).clone()))
        .collect();
    let mut shadow = Shadow::new(tctx, env, 0, ta.pattern(patterns[0]).pat_type);
    let cases = shadow.cases(&ta, patterns.iter().map(|&pattern| (pattern, false, None)));
    let tags: Vec<_> = shadow
        .pats
        .rows
        .iter()
        .filter(|row| row.kind == PatKind::Variant)
        .map(|row| shadow.types[row.ty.0 as usize])
        .collect();
    CHECKS.with_borrow_mut(|checks| checks.close_variants(&mut shadow, &cases));
    let closed = shadow.closed;
    COUNTS.with_borrow_mut(|counts| counts.closed += closed);
    tctx.typed = ta;
    let new = rows_of(tctx.type_ctx, &tags);
    tctx.type_ctx.restore_type_state(types);
    tctx.unify_state.restore_backtrack_state(pairs);
    Some(Closing { tags, new })
}

pub(super) fn after_closing(ctx: &TypeContext, closing: Option<Closing>) {
    let Some(Closing { tags, new }) = closing else {
        return;
    };
    compare("closed", new, rows_of(ctx, &tags));
}

/// Each row: whether it is closed and named, and what each tag is.
fn rows_of(ctx: &TypeContext, tags: &[(TypeExprRef, EnvRef)]) -> Vec<String> {
    let row = |&(ty, env): &(TypeExprRef, EnvRef)| {
        let row = pm_row_of(ctx, &pm_pattern_env(ctx, env), ty);
        let mut text = format!(
            "closed {} named {}:",
            row.row_closed,
            row.row_name.is_some()
        );
        for (name, field) in row.row_fields.iter() {
            let is = match crate::types::btype::row_field_repr(ctx, field) {
                RowField::Rabsent => "absent",
                RowField::Rpresent(_) => "present",
                RowField::Reither { matched: true, .. } => "matched",
                RowField::Reither { matched: false, .. } => "unmatched",
            };
            text.push_str(&format!(" {} {is}", name.as_str()));
        }
        text
    };
    tags.iter().map(row).collect()
}
