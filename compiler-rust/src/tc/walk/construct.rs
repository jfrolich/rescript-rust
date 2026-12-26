//! Tuples, arrays, constructors, dicts and literals with spreads
//! (CHECKER_REWRITE.md 10.22, decisions 82, 94 and 135). What each asks of its type is shared with the patterns
//! (`super::super::pattern`). (R5b-2)

use super::super::Stop;
use super::super::decl::{MEMBER_ARGS_SHIFT, predefined_index};
use super::super::graph::{GENERIC, NONE, Node, TUPLE, Ty};
use super::super::pattern::constructor;
use super::super::scope::POSITIVE;
use super::super::unify::{Clash, GADT_LOCAL};
use super::{ErrorKind, Flow, FrameKind, NONEXPANSIVE, Typed, Walk, Walker};
use crate::parse_arena::ExprIdx;
use crate::parser::ast::{DictEntry, ExpressionDesc, SpreadElement, SpreadKind};
use smallvec::SmallVec;

const ARRAY: u32 = predefined_index("array");
const DICT: u32 = predefined_index("dict");
const LIST: u32 = predefined_index("list");

/// The slots of a frame before those of its parts: the flags of the answer so
/// far; the member of a constructor; the node's type, or [`NONE`] when it is
/// made of those of its parts; the type of the tuple nobody wrote around the
/// parts, or [`NONE`]; for a polymorphic variant its tag, a `Name`.
pub(super) const PARTS: usize = 4;

impl<'a> Walker<'a> {
    /// `Pexp_tuple` (compiler/ml/typecore.ml:2940-2959). Cost:
    /// `Walker::tuple_types`, or one node when no type is expected.
    pub(super) fn enter_tuple(
        &mut self,
        node: ExprIdx,
        parts: &'a [ExprIdx],
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.push_frame(node, FrameKind::Parts, walk);
        let ty = walk.expected.0;
        self.w
            .values
            .extend_from_slice(&[NONEXPANSIVE, NONE, ty, NONE]);
        if ty == NONE {
            let slots = self.w.values.len();
            self.w.values.resize(slots + parts.len(), NONE);
        } else {
            self.tuple_types(parts.len(), walk.expected, GENERIC)
                .map_err(|_clash| self.clash(node))?;
        }
        self.next_expression()
    }

    /// `Pexp_array` (3228-3246). The elements are typed in order, each against the
    /// type of all. Cost: [`Walker::enter_container`].
    pub(super) fn enter_array(
        &mut self,
        node: ExprIdx,
        parts: &'a [ExprIdx],
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let (_, element) = self.enter_container(node, ARRAY, walk)?;
        let slots = self.w.values.len();
        self.w.values.resize(slots + parts.len(), element.0);
        self.next_expression()
    }

    /// The frame of a literal of a `container` (`array`, `list` or `dict`), its
    /// parts not yet: the type of the literal and that of the elements. It is
    /// expansive, an empty one too (2112, 2134). Cost: `Walker::element_type`, or
    /// two nodes when no type is expected.
    fn enter_container(
        &mut self,
        node: ExprIdx,
        container: u32,
        walk: Walk,
    ) -> Result<(Ty, Ty), Stop> {
        self.push_frame(node, FrameKind::Parts, walk);
        let (ty, element) = if walk.expected.0 == NONE {
            let g = &mut self.annot.c.g;
            let element = super::super::decl::variable(g);
            (constructor(g, container, &[element]), element)
        } else {
            let element = self
                .element_type(container, walk.expected, GENERIC)
                .map_err(|_clash| self.clash(node))?;
            (walk.expected, element)
        };
        self.w.values.extend_from_slice(&[0, NONE, ty.0, NONE]);
        Ok((ty, element))
    }

    /// The type a spread in such a literal must have: `container<element>`, one of its
    /// own for each (`container_type`, 3271 and 3284; `dict_type`, 3247), so that none has
    /// the name of another's or of the expected type. One node.
    fn spread_type(&mut self, container: u32, element: Ty, walk: Walk) -> Ty {
        let g = &mut self.annot.c.g;
        let spread = constructor(g, container, &[element]);
        if walk.expected.0 != NONE {
            g.nodes[spread.0 as usize].level = GENERIC;
        }
        spread
    }

    /// `Pexp_dict` (3246-3267): an entry is an element, a spread a `dict`, in the
    /// order written. Keys may be repeated. Cost: [`Walker::enter_container`], one
    /// node a spread, and O(entries), no step. (R5b-6)
    pub(super) fn enter_dict(
        &mut self,
        node: ExprIdx,
        entries: &'a [DictEntry],
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.w.rows.unbridged = true;
        let types = self.enter_container(node, DICT, walk)?;
        for entry in entries {
            let ty = match entry {
                DictEntry::Pdict_entry(..) => types.1,
                DictEntry::Pdict_spread(_) => self.spread_type(DICT, types.1, walk),
            };
            self.w.values.push(ty.0);
        }
        self.next_expression()
    }

    /// `Pexp_spread` (3268-3290). OCaml types the literals and the chains of `::` its
    /// items are grouped into (compiler/ml/ast_spread.ml:47), whose places are
    /// ghosts and which cannot fail themselves: what is left is an item against the
    /// type of the elements and a spread against the container, in the order written.
    /// Cost: [`Walker::enter_container`], one node a spread, and O(elements), no step.
    /// (R5b-6)
    pub(super) fn enter_spread(
        &mut self,
        node: ExprIdx,
        kind: SpreadKind,
        elements: &'a [SpreadElement],
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.w.rows.unbridged = true;
        let container = match kind {
            SpreadKind::Spread_array => ARRAY,
            SpreadKind::Spread_list => LIST,
        };
        let types = self.enter_container(node, container, walk)?;
        for element in elements {
            let ty = match element {
                SpreadElement::Pspread_item(_) => types.1,
                SpreadElement::Pspread(_) => self.spread_type(container, types.1, walk),
            };
            self.w.values.push(ty.0);
        }
        self.next_expression()
    }

    /// `type_construct` (4675-4775), up to its first argument. Cost:
    /// `Walker::constructor` and `Walker::construct_types`.
    pub(super) fn enter_construct(&mut self, node: ExprIdx, walk: Walk) -> Result<Flow, Stop> {
        let arena = self.annot.arena;
        let expression = arena.get_expanded_expr(node);
        let ExpressionDesc::Pexp_construct(lid, arguments) = &expression.pexp_desc else {
            unreachable!("a constructor");
        };
        let loc = expression.pexp_loc.0;
        let member = self.constructor(lid, walk.expected, POSITIVE, loc)?;
        let flags = self.decls.members[member as usize].flags;
        let arity = (flags >> MEMBER_ARGS_SHIFT) as usize;
        let written = arena.expr_list(arguments.txt);
        // `normalize_constructor_expr_args` (1311-1315).
        let provided = match written {
            [one] if arity > 1 => match &arena.get_expanded_expr(*one).pexp_desc {
                ExpressionDesc::Pexp_tuple(parts) => arena.expr_list(*parts).len(),
                _ => 1,
            },
            written => written.len(),
        };
        let tuple = provided > 1 && arity == 1;
        if provided != arity && !tuple {
            let count = provided as u32;
            return Err(self.refuse(ErrorKind::ConstructorArityMismatch, loc, count));
        }
        self.push_frame(node, FrameKind::Parts, walk);
        let slot = self.w.values.len();
        self.w
            .values
            .extend_from_slice(&[NONEXPANSIVE, member, NONE, NONE]);
        let typed = match walk.expected.0 {
            NONE => self.construct_types(member, walk.expected),
            _ if self.annot.c.gadt & GADT_LOCAL != 0 => {
                self.separate_construct_types(member, walk.expected)
            }
            _ => {
                let expected = self.instance_of(walk.expected);
                self.construct_types(member, expected)
            }
        };
        let ty = typed.map_err(|_clash| self.clash(node))?;
        self.w.values[slot + 2] = ty.0;
        if tuple {
            let ty = self.w.values.pop().expect("one argument");
            self.w.values[slot + 3] = ty;
            self.tuple_types(provided, Ty(ty), GENERIC)
                .map_err(|_clash| self.refuse(ErrorKind::ExprTypeClash, arguments.loc.0, NONE))?;
        }
        self.next_expression()
    }

    /// [`Walker::construct_types`] under the equations of a match (`separate`,
    /// 4706-4748): what `expected` says of the arguments and of the result is copied, so
    /// that an argument whose type an equation changes does not change the result. The
    /// types pushed are generic: an argument meets a copy of its own, and then the one that
    /// shares its variables with the result (`type_argument`, 4360-4363), which the last
    /// slot of the frame holds in a tuple. Two copies of the member's types, one of
    /// `expected` and one unification. (R6c)
    fn separate_construct_types(&mut self, member: u32, expected: Ty) -> Result<Ty, Clash> {
        let row = self.decls.members[member as usize];
        let mut copies = std::mem::take(&mut self.decls.uses.copies);
        copies.clear();
        let c = &mut *self.annot.c;
        c.g.begin_def();
        c.g.begin_def();
        let result =
            c.instance_constructor(&self.decls.types[row.types()], row.result, &mut copies);
        c.g.end_def();
        c.generalize_structure(result, c.g.level);
        let own = c.copy(result);
        let expected = c.copy_in(expected);
        let unified = self.unify(own, expected);
        let c = &mut *self.annot.c;
        c.g.end_def();
        for &argument in &copies {
            c.generalize_structure(argument, c.g.level);
        }
        c.generalize_structure(result, c.g.level);
        let arguments = SmallVec::<[Ty; 4]>::from_slice(&copies);
        self.w.values.extend(arguments.iter().map(|ty| ty.0));
        copies.clear();
        let result = c.instance_constructor(&arguments, result, &mut copies);
        c.join_copies();
        if !copies.is_empty() {
            let level = c.g.level;
            let b = c.g.lists.len() as u32;
            c.g.lists.extend_from_slice(&copies);
            let head = TUPLE | (copies.len() as u32) << 8;
            let last = c.g.push(Node {
                head,
                level,
                a: NONE,
                b,
            });
            let slot = self.w.values.len() - copies.len() - 1;
            self.w.values[slot] = last.0;
        }
        self.decls.uses.copies = copies;
        unified.map(|()| result)
    }

    /// Argument `at` of `node`, a constructor of [`Walker::separate_construct_types`], is
    /// typed, and meets the type that `last` holds for it. One unification.
    #[cold]
    fn separate_part(&mut self, node: ExprIdx, at: u32, last: Ty, ty: Ty) -> Result<(), Stop> {
        let arena = self.annot.arena;
        let ExpressionDesc::Pexp_construct(_, parts) = &arena.get_expanded_expr(node).pexp_desc
        else {
            return Ok(());
        };
        let written = arena.expr_list(parts.txt);
        let types = self.node_of(last);
        if types.tag() != TUPLE || types.arity() as usize != written.len() {
            return Ok(());
        }
        let expected = self.annot.c.g.lists[(types.b + at) as usize];
        self.unify_exp(written[at as usize], ty, expected)
    }

    /// The next part of the innermost frame, or its answer when there is none
    /// left. O(1); the last time O(parts) for a tuple of which no type was
    /// expected, no step.
    pub(super) fn next_expression(&mut self) -> Result<Flow, Stop> {
        let arena = self.annot.arena;
        let frame = *self.w.frames.last().expect("a frame is open");
        let (base, state) = (frame.base as usize, frame.state as usize);
        let slots = base + PARTS;
        let count = self.w.values.len() - slots;
        if state < count {
            // `C((a, b))` of a constructor with two arguments has the parts of the tuple.
            let argument = |written: &[ExprIdx]| match written {
                [one] if count > 1 => match &arena.get_expanded_expr(*one).pexp_desc {
                    ExpressionDesc::Pexp_tuple(parts) => arena.expr_list(*parts)[state],
                    _ => unreachable!("the arguments were counted"),
                },
                written => written[state],
            };
            let part = match &arena.get_expanded_expr(frame.node).pexp_desc {
                ExpressionDesc::Pexp_tuple(parts) | ExpressionDesc::Pexp_array(parts) => {
                    arena.expr_list(*parts)[state]
                }
                ExpressionDesc::Pexp_construct(_, parts) => argument(arena.expr_list(parts.txt)),
                ExpressionDesc::Pexp_variant(tag) => argument(arena.expr_list(tag.1.txt)),
                ExpressionDesc::Pexp_dict(entries) => match &entries[state] {
                    DictEntry::Pdict_entry(_, value) | DictEntry::Pdict_spread(value) => *value,
                },
                ExpressionDesc::Pexp_spread(_, elements) => {
                    arena.spread_element_list(*elements)[state].expr()
                }
                _ => unreachable!("an expression with a list of parts"),
            };
            let ty = Ty(self.w.values[slots + state]);
            return Ok(self.child(part, frame.walk.expect(ty)));
        }
        let &[flags, member, ty, tag] = &self.w.values[base..slots] else {
            unreachable!("{PARTS} slots");
        };
        if member != NONE {
            let (owner, _) = self.owner(member);
            if self.members_of(owner).private {
                let loc = self.location(frame.node);
                return Err(self.refuse(ErrorKind::PrivateType, loc, NONE));
            }
        }
        if ty == NONE
            && let ExpressionDesc::Pexp_variant(_) = &arena.get_expanded_expr(frame.node).pexp_desc
        {
            return self.leave_variant(flags, tag);
        }
        let ty = if ty == NONE {
            self.tuple_of_parts(slots)
        } else {
            self.instance_of(Ty(ty))
        };
        self.pop_frame();
        Ok(self.done(frame.node, Typed { ty, flags }, member))
    }

    /// The tuple of the types in the slots from `slots` on. O(parts), no step.
    pub(super) fn tuple_of_parts(&mut self, slots: usize) -> Ty {
        let g = &mut self.annot.c.g;
        let b = g.lists.len() as u32;
        let parts = &self.w.values[slots..];
        let head = TUPLE | (parts.len() as u32) << 8;
        g.lists.extend(parts.iter().map(|&part| Ty(part)));
        let level = g.level;
        g.push(Node {
            head,
            level,
            a: NONE,
            b,
        })
    }

    /// A part is typed. O(1).
    pub(super) fn resume_parts(&mut self, frame: usize, part: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let base = open.base as usize;
        let last = self.w.values[base + PARTS - 1];
        if last != NONE && self.annot.c.gadt & GADT_LOCAL != 0 {
            self.separate_part(open.node, open.state, Ty(last), part.ty)?;
        }
        self.w.values[base] &= part.flags;
        self.w.values[base + PARTS + open.state as usize] = part.ty.0;
        self.w.frames[frame].state += 1;
        self.next_expression()
    }
}
