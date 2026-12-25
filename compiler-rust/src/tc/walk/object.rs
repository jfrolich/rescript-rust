//! Objects as expressions (CHECKER_REWRITE.md, "R6b as designed", decision 149).

use super::super::Stop;
use super::super::decl::predefined_index;
use super::super::graph::{NONE, Ty};
use super::super::pattern::constructor;
use super::super::rows::{Access, NoField, cell_node};
use super::super::segment::ExtraDescriptor;
use super::{ErrorKind, Flow, FrameKind, NONEXPANSIVE, Typed, Walk, Walker};
use crate::parse_arena::ExprIdx;
use crate::parser::ast::{ExpressionDesc, Label, Loc};

const UNIT: u32 = predefined_index("unit");

/// The bit of the second slot of a literal's field: a later one has its name.
const SHADOWED: u32 = 1 << 31;

/// The fields of a literal as the tree has them.
type Fields = [(Loc<Label>, ExprIdx)];

impl<'a> Walker<'a> {
    // ----- `{"l": e, ..}` -----

    /// `Pexp_object_literal` (compiler/ml/typecore.ml:3634-3673) up to its first
    /// field. Nothing of what is expected of the whole goes to a field.
    ///
    /// Slots: two a field, its type, and the first field of its name with
    /// [`SHADOWED`]. State `i` is field `i`.
    ///
    /// Cost: 1 step a field and a hash of its name, twice with the end.
    pub(super) fn enter_object_literal(
        &mut self,
        node: ExprIdx,
        fields: &'a Fields,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        self.push_frame(node, FrameKind::ObjectLiteral, walk);
        let base = self.w.values.len();
        // No field is typed while the names are read, so no literal below
        // takes the places away.
        let literal = self.w.matching.begin();
        for (at, (label, _)) in fields.iter().enumerate() {
            #[cfg(test)]
            super::super::steps::tick();
            let name = self.annot.part_name(&label.txt).0 as usize;
            let mut first = at as u32;
            if let Some(before) = self.w.matching.place(literal, name, first) {
                let slot = &mut self.w.values[base + 2 * before as usize + 1];
                first = *slot;
                *slot |= SHADOWED;
            }
            self.w.values.extend_from_slice(&[NONE, first]);
        }
        self.next_object_field(fields)
    }

    /// The field of the innermost frame's state, or the end of the literal. A name
    /// written again is typed against the type the first field of it has. O(1).
    fn next_object_field(&mut self, fields: &'a Fields) -> Result<Flow, Stop> {
        let frame = *self.w.frames.last().expect("a frame is open");
        let (base, at) = (frame.base as usize, frame.state as usize);
        let Some(&(_, value)) = fields.get(at) else {
            return self.leave_object_literal(fields);
        };
        let first = (self.w.values[base + 2 * at + 1] & !SHADOWED) as usize;
        // Of a first field this is `NONE` still: nothing is expected of it.
        let expected = Ty(self.w.values[base + 2 * first]);
        Ok(self.child(value, frame.walk.expect(expected)))
    }

    /// A field of a literal is typed. O(1).
    pub(super) fn resume_object_literal(
        &mut self,
        frame: usize,
        field: Typed,
    ) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let arena = self.annot.arena;
        let ExpressionDesc::Pexp_object_literal(fields) =
            &arena.get_expanded_expr(open.node).pexp_desc
        else {
            unreachable!("an object literal");
        };
        self.w.values[(open.base + 2 * open.state) as usize] = field.ty.0;
        self.w.frames[frame].state += 1;
        self.next_object_field(fields)
    }

    /// The type of a literal (3649-3673): closed, no field settable, the fields as
    /// they are written, of two of one name the last. A literal is expansive
    /// (`is_nonexpansive`, 2036-2170, has no arm for it). 1 step and four nodes a
    /// field, and one unification.
    fn leave_object_literal(&mut self, fields: &'a Fields) -> Result<Flow, Stop> {
        let base = self.w.frames.last().expect("a frame is open").base as usize;
        let level = self.annot.c.g.level;
        let mut rest = self.annot.c.extended(level, ExtraDescriptor::Nil, &[]);
        for (at, (label, _)) in fields.iter().enumerate().rev() {
            #[cfg(test)]
            super::super::steps::tick();
            if self.w.values[base + 2 * at + 1] & SHADOWED != 0 {
                continue;
            }
            let name = self.annot.part_name(&label.txt).0;
            let ty = Ty(self.w.values[base + 2 * at]);
            let c = &mut *self.annot.c;
            let ty = c.extended(level, ExtraDescriptor::Poly, &[ty]);
            let mutability = c.g.push(cell_node(false)).0;
            rest = c.extended(level, ExtraDescriptor::Field { name, mutability }, &[ty, rest]);
        }
        let ty = self.annot.c.extended(level, ExtraDescriptor::Object, &[rest]);
        let frame = self.pop_frame();
        self.result(frame.node, frame.walk, Typed { ty, flags: 0 }, NONE)
    }

    // ----- `e["l"]` and `e["l"] = e` -----

    /// The object of `e["l"]` is typed (3676-3698). An object without the field is
    /// an error at the object. `Checker::object_field`, one instance and one
    /// unification.
    pub(super) fn resume_object_get(&mut self, object: Typed) -> Result<Flow, Stop> {
        let frame = self.pop_frame();
        let arena = self.annot.arena;
        let ExpressionDesc::Pexp_object_get(get) = &arena.get_expanded_expr(frame.node).pexp_desc
        else {
            unreachable!("a read of an object");
        };
        let (source, label) = &**get;
        let name = self.annot.part_name(&label.txt).0;
        let field = self
            .annot
            .c
            .object_field(object.ty, name, Access::Read)
            .map_err(|_missing| self.undefined_method(*source, name))?;
        let (ty, _) = self.field_instance(field, false);
        self.result(frame.node, frame.walk, Typed { ty, flags: 0 }, NONE)
    }

    /// The object of `e["l"] = e` is typed, or its value (3699-3729).
    ///
    /// Slots: the variables of a polymorphic field, whose value is typed one level
    /// up, at an instance they stay variables of (`type_object_field_value`,
    /// 4285-4296); unlike a record's field there is one attempt.
    ///
    /// Cost: `Checker::object_field`, one instance, and for a polymorphic field
    /// [`Walker::stay_general`].
    pub(super) fn resume_object_set(&mut self, frame: usize, child: Typed) -> Result<Flow, Stop> {
        let open = self.w.frames[frame];
        let arena = self.annot.arena;
        let ExpressionDesc::Pexp_object_set(set) = &arena.get_expanded_expr(open.node).pexp_desc
        else {
            unreachable!("a write of an object");
        };
        let (source, label, value) = &**set;
        if open.state == 0 {
            self.w.frames[frame].state = 1;
            let name = self.annot.part_name(&label.txt).0;
            let field = match self.annot.c.object_field(child.ty, name, Access::Write) {
                Ok(field) => field,
                Err(NoField::Missing) => return Err(self.undefined_method(*source, name)),
                Err(NoField::NotSettable) => {
                    let loc = self.location(open.node);
                    return Err(self.refuse(ErrorKind::ObjectFieldNotMutable, loc, name));
                }
            };
            let (ty, polymorphic) = self.field_instance(field, true);
            debug_assert_eq!(polymorphic, self.w.values.len() != open.base as usize);
            return Ok(self.child(*value, open.walk.expect(ty)));
        }
        let vars = open.base as usize;
        if self.w.values.len() != vars {
            self.annot.c.g.end_def();
            // `check_univars` (2249-2275).
            if child.flags & NONEXPANSIVE == 0 {
                self.annot.c.generalize_expansive(child.ty);
            }
            if !self.stay_general(vars) {
                let loc = self.location(*value);
                return Err(self.refuse(ErrorKind::LessGeneral, loc, NONE));
            }
        }
        self.pop_frame();
        let ty = constructor(&mut self.annot.c.g, UNIT, &[]);
        self.result(open.node, open.walk, Typed { ty, flags: 0 }, NONE)
    }

    /// `object_field_use_type` (2551-2559) of `field`, the `Poly` of a field, or
    /// for a value it is given (`fixed`) the instance of a polymorphic one that
    /// keeps its variables: they are pushed on `WalkState::values`, and the level
    /// is one more. The answer says whether that was so. One instance.
    fn field_instance(&mut self, field: Ty, fixed: bool) -> (Ty, bool) {
        let c = &mut *self.annot.c;
        let field = c.g.repr(field);
        let node = c.g.nodes[field.0 as usize];
        debug_assert_eq!(c.field_descriptor(node), ExtraDescriptor::Poly);
        if node.arity() == 1 {
            let body = c.g.lists[node.b as usize];
            return (self.instance_of(body), false);
        }
        let mut vars = std::mem::take(&mut self.decls.uses.copies);
        vars.clear();
        if fixed {
            c.g.begin_def();
        }
        let ty = c.instance_poly(fixed, false, field, &mut vars);
        if fixed {
            self.w.values.extend(vars.iter().map(|ty| ty.0));
        }
        self.decls.uses.copies = vars;
        (ty, fixed)
    }

    /// `Undefined_method` at the object `source`. O(1).
    #[cold]
    fn undefined_method(&mut self, source: ExprIdx, name: u32) -> Stop {
        let loc = self.location(source);
        self.refuse(ErrorKind::UndefinedMethod, loc, name)
    }
}
