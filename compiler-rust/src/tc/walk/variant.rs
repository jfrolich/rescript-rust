//! Polymorphic variants as expressions (CHECKER_REWRITE.md, "R6b as designed",
//! decision 144).

use super::super::Stop;
use super::super::graph::{GENERIC, NONE, Ty};
use super::super::segment::RowFieldKind;
use super::construct::PARTS;
use super::{ErrorKind, Flow, FrameKind, NONEXPANSIVE, Typed, Walk, Walker};
use crate::parse_arena::{ExprIdx, ExprList};
use crate::parser::ast::{Label, Loc};
use crate::types::typecore::{int32_literal_fits_ocaml, is_valid_hash_number};

/// What an expected type says of one tag.
enum Known {
    /// Not that it is there: no variant, another tag, one a pattern may
    /// still take away.
    Nothing,
    /// It is there without an argument, and no use changes the row: that of a match
    /// can be static with a variable at its end, which `unify_row` makes `Tnil`
    /// (compiler/ml/ctype.ml:2629-2631).
    Constant,
    /// It is there with an argument of this type.
    Argument(Ty),
}

impl<'a> Walker<'a> {
    /// `Pexp_variant` (compiler/ml/typecore.ml:2959-3015) up to its first
    /// argument. A `Parts` frame, whose type is the expected one when that has
    /// the tag: then it is not unified again (`re`, 2980).
    ///
    /// Both types OCaml expands, the expected one and an instance, are one here:
    /// an instance taken first.
    ///
    /// Cost: a hash of the tag, [`Walker::known_tag`], and for several arguments
    /// `Walker::tuple_types`.
    pub(super) fn enter_variant(
        &mut self,
        node: ExprIdx,
        (tag, arguments): &(Label, Loc<ExprList>),
        walk: Walk,
    ) -> Result<Flow, Stop> {
        // `check_polyvar_name` (374-378).
        if is_valid_hash_number(tag) && !int32_literal_fits_ocaml(tag) {
            let loc = self.location(node);
            return Err(self.refuse(ErrorKind::PolyvarLiteralOverflow, loc, NONE));
        }
        let name = self.annot.part_name(tag).0;
        let count = self.annot.arena.expr_list(arguments.txt).len();
        let (mut whole, mut payload) = (NONE, Ty(NONE));
        if walk.expected.0 != NONE {
            let expected = self.instance_of(walk.expected);
            // Without an argument OCaml unifies (2991-3015).
            let traced = self.is_traced(expected);
            match self.known_tag(expected, name) {
                Known::Constant if count == 0 && !traced => {
                    let typed = Typed { ty: expected, flags: NONEXPANSIVE };
                    return Ok(self.done(node, typed, NONE));
                }
                Known::Argument(ty) if count != 0 => (whole, payload) = (expected.0, ty),
                _ => {}
            }
        }
        self.push_frame(node, FrameKind::Parts, walk);
        self.w
            .values
            .extend_from_slice(&[NONEXPANSIVE, NONE, whole, name]);
        if count > 1 && payload.0 != NONE {
            self.tuple_types(count, payload, GENERIC)
                .map_err(|_clash| self.refuse(ErrorKind::ExprTypeClash, arguments.loc.0, NONE))?;
        } else {
            let slots = self.w.values.len();
            self.w.values.resize(slots + count, payload.0);
        }
        self.next_expression()
    }

    /// What `expected` says of the tag `name`. One head expansion and 1 step a
    /// tag of the row.
    fn known_tag(&mut self, expected: Ty, name: u32) -> Known {
        let head = self.head_of(expected);
        let (mut found, mut settled) = (None, true);
        let row = self.annot.c.read_row(head, |tag, field| {
            settled &= !matches!(field.kind, RowFieldKind::Either { .. });
            if tag == name && field.kind == RowFieldKind::Present {
                found = Some(field.first);
            }
        });
        match (row, found) {
            (Some((true, end)), Some(Ty(NONE)))
                if settled && self.annot.c.is_nil(self.annot.c.g.nodes[end.0 as usize]) =>
            {
                Known::Constant
            }
            (Some(_), Some(ty)) if ty.0 != NONE => Known::Argument(ty),
            _ => Known::Nothing,
        }
    }

    /// The arguments of the innermost frame are typed, a tag its expected type
    /// does not have: `rue` of the row of that tag alone (2996-3015), several
    /// arguments being a tuple. O(arguments) and one unification.
    pub(super) fn leave_variant(&mut self, flags: u32, tag: u32) -> Result<Flow, Stop> {
        let base = self.w.frames.last().expect("a frame is open").base as usize;
        let slots = base + PARTS;
        let payload = match self.w.values[slots..] {
            [] => Ty(NONE),
            [one] => Ty(one),
            _ => self.tuple_of_parts(slots),
        };
        let ty = self.annot.c.tag_row(tag, payload);
        let frame = self.pop_frame();
        self.result(frame.node, frame.walk, Typed { ty, flags }, NONE)
    }
}
