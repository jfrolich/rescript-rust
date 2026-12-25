//! What the checks of a match ask, answered by the tables of the walk.

use super::check::{Found, Host, Literal, On, OnSet, Runtime};
use super::matrix::{Node, RowIs, Tag, Types};
use super::print;
use crate::parse_arena::{LocIdx, ParseArena};
use crate::tc::decl::{MEMBER_OPTIONAL, VARIANT, predefined_index};
use crate::tc::expand::ExpandMode;
use crate::tc::graph::{CONSTR, NONE, Ty};
use crate::tc::members::Run;
use crate::tc::pattern::{Pats, PossibleMode};
use crate::tc::scope::{Key, Warning, WarningKind};
use crate::tc::segment::{LiteralRow, RuntimeConstructorRow, Segment};
use crate::tc::walk::Walker;
use crate::tc::{Declined, Stop};
use crate::types::variant_runtime::{ConstructorCase, LiteralTag};
use std::cell::Cell;

/// One constructor at run time, where its variant is declared.
enum CaseOf<'a> {
    /// Its name; whether it is a constant.
    Plain(&'a str, bool),
    Own(&'a ConstructorCase),
    Foreign(&'a Segment, RuntimeConstructorRow),
}

/// The walk, asked about one match.
pub(super) struct Asked<'w, 'a> {
    pub walker: &'w mut Walker<'a>,
    /// The type of what is matched.
    pub ty: Ty,
    /// The texts of constants that are in no pattern of the match. Their
    /// indices count down from [`NONE`], which is the empty text of a literal
    /// the parser could not read.
    made: Vec<String>,
    /// A question that no slice answers yet, or a member that could not be
    /// translated. The check ends with it.
    pub stopped: Cell<Option<Stop>>,
}

impl<'w, 'a> Asked<'w, 'a> {
    pub fn new(walker: &'w mut Walker<'a>, ty: Ty) -> Self {
        Asked {
            walker,
            ty,
            made: Vec::new(),
            stopped: Cell::new(None),
        }
    }

    fn stop(&self, stop: Stop) {
        self.stopped.set(self.stopped.get().or(Some(stop)));
    }

    /// The type of a member that a pattern has, and the member's position in
    /// it. O(1): the result of a member is its declaration's own node.
    fn owner(&self, member: u32) -> (u32, u32) {
        let result = self.walker.decls.members[member as usize].result;
        let node = self.walker.annot.c.g.nodes[result.0 as usize];
        debug_assert_eq!(node.tag(), CONSTR);
        (node.a, member - self.run(node.a).first)
    }

    fn run(&self, owner: u32) -> Run {
        self.walker.known_members(owner)
    }

    /// The declaration of a type of another unit. O(1).
    fn foreign(&self, owner: u32) -> Option<(&Segment, u32)> {
        let row = self.run(owner).row;
        if row == NONE {
            return None;
        }
        let row = self.walker.annot.st.foreign.rows[row as usize];
        let unit = &self.walker.annot.scopes.units[row.unit as usize];
        Some((&*unit.segment, row.declaration))
    }

    /// The constructor of `owner` at `position` as it is at run time. O(1), and a
    /// binary search of the unit's declarations that say so.
    fn case_of(&self, owner: u32, position: u32) -> CaseOf<'_> {
        if let Some((segment, declaration)) = self.foreign(owner) {
            return CaseOf::Foreign(segment, segment.cases(declaration)[position as usize]);
        }
        let decls = &self.walker.decls;
        if let Some(layout) = decls.layout(owner) {
            return CaseOf::Own(&layout.constructors[position as usize]);
        }
        let member = self.run(owner).first + position;
        let constant = decls.members[member as usize].types().is_empty();
        CaseOf::Plain(self.member_text(member), constant)
    }

    fn member_text(&self, member: u32) -> &str {
        let name = self.walker.decls.members[member as usize].name;
        self.walker.annot.scopes.names.text(name)
    }
}

impl Types for Asked<'_, '_> {
    fn constructors(&self, owner: u32) -> u32 {
        self.run(owner).len
    }
    fn arity(&self, owner: u32, position: u32) -> u32 {
        self.walker.arity_in(self.run(owner), position)
    }
    /// No pattern has a tag yet. (R6b)
    fn row(&mut self, _node: Node, _out: &mut Vec<Tag>) -> RowIs {
        self.stop(Stop::Declined(Declined::VariantExpression));
        RowIs {
            closed: true,
            fixed: true,
        }
    }
    fn close(&mut self, _node: Node) {
        self.stop(Stop::Declined(Declined::VariantExpression));
    }
}

impl Host for Asked<'_, '_> {
    fn pats(&self) -> &Pats {
        &self.walker.w.pats
    }
    fn pats_mut(&mut self) -> &mut Pats {
        &mut self.walker.w.pats
    }
    fn text(&self, text: u32) -> &str {
        if text == NONE {
            return "";
        }
        match self.made.get((NONE - 1 - text) as usize) {
            Some(made) => made,
            None => self
                .walker
                .annot
                .arena
                .get_string(crate::intern::StrIdx::from_raw(text)),
        }
    }
    fn add_text(&mut self, text: &str) -> u32 {
        self.made.push(text.to_owned());
        NONE - self.made.len() as u32
    }
    /// A pattern of a counterexample has none, which is `Location.none`.
    fn is_ghost(&self, loc: u32) -> bool {
        loc == NONE || self.walker.annot.arena.loc_ghost(LocIdx(loc))
    }
    fn constructor(&mut self, member: u32) -> (u32, u32) {
        let (owner, position) = self.owner(member);
        let c = &mut *self.walker.annot.c;
        // `A` of `type a = b = A | B` is `b`'s, also when `a` is private.
        let owner = c.types.end_of(&mut c.g, owner);
        self.walker.members_of(owner);
        (owner, position)
    }
    fn member(&mut self, owner: u32, position: u32) -> u32 {
        self.walker.member(owner, position).unwrap_or_else(|stop| {
            self.stop(stop);
            0
        })
    }
    fn label(&self, member: u32) -> (u32, u32) {
        let (owner, position) = self.owner(member);
        (position, self.run(owner).len)
    }
    fn label_like(&mut self, member: u32, position: u32) -> u32 {
        let (owner, own) = self.owner(member);
        if own == position {
            return member;
        }
        self.member(owner, position)
    }
    fn is_optional(&self, member: u32) -> bool {
        self.walker.decls.members[member as usize].flags & MEMBER_OPTIONAL != 0
    }
    fn label_name(&self, member: u32) -> &str {
        self.member_text(member)
    }
    fn constructor_name(&self, member: u32) -> &str {
        self.member_text(member)
    }
    fn constructor_at(&self, owner: u32, position: u32) -> &str {
        match self.case_of(owner, position) {
            CaseOf::Plain(name, _) => name,
            CaseOf::Own(case) => match case {
                ConstructorCase::Constant(tag) => tag.name.as_str(),
                ConstructorCase::Block(block) => block.tag().name.as_str(),
            },
            CaseOf::Foreign(segment, case) => {
                let (RuntimeConstructorRow::Constant { name, .. }
                | RuntimeConstructorRow::Tagged { name, .. }
                | RuntimeConstructorRow::Untagged { name, .. }) = case;
                segment.text(name)
            }
        }
    }
    /// No pattern has a tag yet. (R6b)
    fn tag_name(&self, _tag: u32) -> &str {
        self.stop(Stop::Declined(Declined::VariantExpression));
        ""
    }
    fn binder_name(&self, binder: u32) -> &str {
        let scopes = &*self.walker.annot.scopes;
        let key = Key(scopes.binders.key[binder as usize]);
        scopes.names.text(key.name())
    }
    fn is_absent(&self, _pat: u32) -> bool {
        self.stop(Stop::Declined(Declined::VariantExpression));
        false
    }
    fn is_untagged(&self, owner: u32) -> bool {
        self.run(owner).kind == VARIANT
            && match self.foreign(owner) {
                Some((segment, declaration)) => {
                    let details = segment.signature.type_details[declaration as usize];
                    segment.signature.layouts[details.representation as usize].unboxed
                }
                None => {
                    let layout = self.walker.decls.layout(owner);
                    layout.is_some_and(|layout| layout.unboxed)
                }
            }
    }
    /// `pattern_literal` (compiler/ml/parmatch.ml:2275): a `bool` is one, and `()`,
    /// `list{}` and `None` are none.
    fn runtime(&self, owner: u32, position: u32) -> Runtime<'_> {
        if owner == predefined_index("bool") {
            return Runtime::Constant(Literal::Bool(position == 1));
        }
        if [
            predefined_index("unit"),
            predefined_index("list"),
            predefined_index("option"),
        ]
        .contains(&owner)
        {
            return Runtime::Tagged;
        }
        match self.case_of(owner, position) {
            CaseOf::Plain(name, true) => Runtime::Constant(Literal::String(name)),
            CaseOf::Plain(_, false) => Runtime::Tagged,
            CaseOf::Own(ConstructorCase::Constant(tag)) => Runtime::Constant(match &tag.literal {
                LiteralTag::String(text) => Literal::String(text),
                LiteralTag::Int(value) => Literal::Int(*value),
                LiteralTag::Float(text) => Literal::Float(text),
                LiteralTag::BigInt(text) => Literal::Bigint(text),
                LiteralTag::Bool(value) => Literal::Bool(*value),
                LiteralTag::Null => Literal::Null,
                LiteralTag::Undefined => Literal::Undefined,
            }),
            CaseOf::Own(ConstructorCase::Block(block)) => match block.is_untagged() {
                true => Runtime::Untagged,
                false => Runtime::Tagged,
            },
            CaseOf::Foreign(segment, RuntimeConstructorRow::Constant { literal, .. }) => {
                Runtime::Constant(match segment.signature.literals[literal as usize] {
                    LiteralRow::String(text) => Literal::String(segment.text(text)),
                    LiteralRow::Int(value) => Literal::Int(value),
                    LiteralRow::Float(text) => Literal::Float(segment.text(text)),
                    LiteralRow::BigInt(text) => Literal::Bigint(segment.text(text)),
                    LiteralRow::Bool(value) => Literal::Bool(value),
                    LiteralRow::Null => Literal::Null,
                    LiteralRow::Undefined => Literal::Undefined,
                })
            }
            CaseOf::Foreign(_, RuntimeConstructorRow::Untagged { .. }) => Runtime::Untagged,
            CaseOf::Foreign(_, RuntimeConstructorRow::Tagged { .. }) => Runtime::Tagged,
        }
    }
    fn holds_bool(&mut self, owner: u32, position: u32) -> bool {
        let member = self.member(owner, position);
        let types = self.walker.decls.members[member as usize].types();
        // An inline record, or a member that stopped the check.
        if types.len() != 1 {
            return false;
        }
        let ty = self.walker.decls.types[types.start];
        let c = &mut *self.walker.annot.c;
        let head = c.expand_head(ty, ExpandMode::Safe).unwrap_or(ty);
        let head = c.g.repr(head);
        let node = c.g.nodes[head.0 as usize];
        node.tag() == CONSTR && node.a == predefined_index("bool")
    }
    fn bool_owner(&self) -> u32 {
        predefined_index("bool")
    }
    fn is_extendable(&self, owner: u32) -> bool {
        ![
            predefined_index("bool"),
            predefined_index("list"),
            predefined_index("unit"),
            predefined_index("option"),
        ]
        .contains(&owner)
    }
    fn is_on(&self, warning: On) -> bool {
        let OnSet(set) = self.walker.w.match_warnings;
        set & 1 << warning as u8 != 0
    }
    fn warn(&mut self, loc: u32, found: Found) {
        let a = self.walker.w.found.len() as u32;
        self.walker.w.found.push(found);
        self.walker.annot.scopes.warnings.push(Warning {
            kind: WarningKind::Match,
            loc,
            a,
            b: 0,
        });
    }
    fn possible(
        &mut self,
        pat: u32,
        explode: u32,
        mode: PossibleMode,
    ) -> Result<Option<u32>, Stop> {
        match self.stopped.get() {
            Some(stop) => Err(stop),
            None => self.walker.possible(pat, self.ty, explode, mode),
        }
    }
    fn print(&mut self, pat: u32) -> String {
        let mut arena = ParseArena::new();
        arena.reserve_typecheck_synthetic_capacity();
        print::print(self, &arena, pat)
    }
}
