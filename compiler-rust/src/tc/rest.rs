//! `{a, ...R.t<..> as rest}` in a pattern (CHECKER_REWRITE.md 10.22, decisions 340 to
//! 347). Line numbers without a file are compiler/ml/typecore_record_rest.ml's.

use super::decl::{NOT_LOCAL, RECORD, RECORD_ARRAY, own_type, variable};
use super::expand::{PLAIN_PARAMS, PRIVATE};
use super::graph::{CONSTR, NONE, Ty};
use super::name_table::Name;
use super::pattern::{FIELD_OPTIONAL, constructor};
use super::scope::{Binder, BinderKind, WarningKind};
use super::segment::RecordRepresentationRow;
use super::walk::{ErrorKind, Walker};
use super::{Declined, Stop};
use crate::parse_arena::PatIdx;
use crate::parser::ast::{CoreTypeDesc, RecordPatRest};

/// The record pattern a rest belongs to, its fields typed.
#[derive(Clone, Copy)]
pub(super) struct Matched {
    pub node: PatIdx,
    pub loc: u32,
    /// The type of the record, unified with the one expected.
    pub record: Ty,
    /// Where its fields are in `WalkState::values`, two words each, by position.
    pub slots: usize,
    pub count: usize,
}

impl<'a> Walker<'a> {
    /// `type_record_pat_rest` (113-240): the binder of the rest, whose type is a
    /// GENERIC node `T<args>` (`newgenty`, 136), so that each use copies it; the
    /// arguments keep their level.
    ///
    /// Cost: the annotation's; 1 step, one search by name, one instance of a label and
    /// one unification a field of the two types.
    pub(super) fn record_rest(
        &mut self,
        rest: &'a RecordPatRest,
        matched: Matched,
        binds: BinderKind,
    ) -> Result<Binder, Stop> {
        let arena = self.annot.arena;
        let whole = rest.rest_loc.0;
        let Some(annotation) = rest.rest_type else {
            return Err(self.refuse(ErrorKind::RestWithoutType, whole, NONE));
        };
        let CoreTypeDesc::Ptyp_constr((lid, arguments)) =
            &arena.get_core_type(annotation).ptyp_desc
        else {
            return Err(self.refuse(ErrorKind::RestInvalidType, whole, NONE));
        };
        let place = lid.loc.0;
        let found = self.annot.find_type(arena.get_longident(lid.txt), place);
        let (_, written) = self.annotated(found)?;
        let info = self.annot.c.types.info(written);
        let (flags, arity) = (info.flags, usize::from(info.arity));
        let plain = info.reserved & PLAIN_PARAMS != 0;

        // `type_args_from_annotation` (46-71): no `_` for all of them here.
        let arguments = arena.type_list(*arguments);
        if !arguments.is_empty() && arguments.len() != arity {
            return Err(self.refuse(ErrorKind::TypeArityMismatch, place, NONE));
        }
        let mut args = Vec::with_capacity(arity);
        for at in 0..arity {
            args.push(match arguments.get(at) {
                Some(&argument) => {
                    let ty = self.annot.transl_delayed(argument);
                    self.annotated(ty)?
                }
                None => variable(&mut self.annot.c.g),
            });
        }
        let ty = own_type(&mut self.annot.c.g, written, &args);
        if flags & PRIVATE != 0 || self.members_of(written).private {
            return Err(self.refuse(ErrorKind::PrivateType, place, NONE));
        }
        if !plain && arity != 0 {
            // At the current level: a unification lowers what it meets.
            let node = constructor(&mut self.annot.c.g, written, &args);
            let mark = self.annot.st.values.len();
            self.annot.st.values.extend_from_slice(&args);
            let fits = self.annot.unify_params(written, mark as u32, node);
            self.annot.st.values.truncate(mark);
            if fits.is_err() {
                return Err(self.pattern_clash(place));
            }
        }

        // 143-163.
        let owner = match self.concrete(ty) {
            Some(known) => known.declaration,
            None => return Err(self.refuse(ErrorKind::RestNotRecord, place, NONE)),
        };
        let run = self.members_of(owner);
        if run.private {
            return Err(self.refuse(ErrorKind::PrivateType, place, NONE));
        }
        if run.kind != RECORD {
            return Err(self.refuse(ErrorKind::RestNotRecord, place, NONE));
        }
        if run.unboxed {
            return Err(self.refuse(ErrorKind::RestUnboxed, place, NONE));
        }
        if self.is_array(owner) {
            return Err(self.refuse(ErrorKind::RestArray, place, NONE));
        }

        // `resolve_source_record` (91-107).
        let (source, at) = match self.concrete(matched.record) {
            Some(known) => (known.declaration, matched.loc),
            None => {
                if self.annot.c.unify(matched.record, ty).is_err() {
                    return Err(self.pattern_clash(place));
                }
                (owner, place)
            }
        };
        let from = self.members_of(source);
        if from.kind != RECORD {
            // OCaml stops with an assertion (87).
            return Err(self.refuse(ErrorKind::RestInvalidType, at, NONE));
        }
        if from.unboxed {
            return Err(self.refuse(ErrorKind::RestUnboxed, at, NONE));
        }
        if self.all_labels(source).mutable {
            return Err(self.refuse(ErrorKind::RestMutableSource, at, NONE));
        }

        self.rest_overlap(matched, owner, source, whole)?;
        // 201-213.
        let mut fields = 0;
        for position in 0..from.len {
            #[cfg(test)]
            super::steps::tick();
            if fields < matched.count && self.written_position(matched, fields) == position {
                fields += 1;
                continue;
            }
            let name = self.member_name(source, position);
            if self.position(owner, name).is_none() {
                return Err(self.refuse(ErrorKind::RestFieldMissing, whole, name.0));
            }
        }
        // 214-238.
        let (rest_type, source_type) = (self.at_level(ty), self.at_level(matched.record));
        for position in 0..run.len {
            #[cfg(test)]
            super::steps::tick();
            let name = self.member_name(owner, position);
            let Some(of_source) = self.position(source, name) else {
                return Err(self.refuse(ErrorKind::RestExtraField, place, name.0));
            };
            if self.runtime_name(owner, position) != self.runtime_name(source, of_source) {
                return Err(self.refuse(ErrorKind::RestRuntimeName, place, name.0));
            }
            let field = self.field_type(owner, position, rest_type);
            let field = field?.map_err(|()| self.pattern_clash(place))?;
            let given = self.field_type(source, of_source, source_type);
            let given = given?.map_err(|()| self.pattern_clash(place))?;
            if self.annot.c.unify(field, given).is_err() {
                return Err(self.pattern_clash(place));
            }
        }
        self.variable(matched.node, &rest.rest_name, whole, ty, binds)
    }

    /// 186-200: a field both written and in the rest is an error, or warning 112 when
    /// each such field is written with `?`. 1 step and a search by name a field of the
    /// rest, and a binary search of those written.
    fn rest_overlap(
        &mut self,
        matched: Matched,
        owner: u32,
        source: u32,
        whole: u32,
    ) -> Result<(), Stop> {
        if matched.count == 0 {
            return Ok(());
        }
        let first = self.w.pats.overlaps.len();
        self.w.pats.overlaps.push(0);
        for position in 0..self.members_of(owner).len {
            #[cfg(test)]
            super::steps::tick();
            let name = self.member_name(owner, position);
            let Some(of_source) = self.position(source, name) else {
                continue;
            };
            let (mut low, mut high) = (0, matched.count);
            while low < high {
                let middle = (low + high) / 2;
                if self.written_position(matched, middle) < of_source {
                    low = middle + 1;
                } else {
                    high = middle;
                }
            }
            if low == matched.count || self.written_position(matched, low) != of_source {
                continue;
            }
            if self.w.values[matched.slots + 2 * low] & FIELD_OPTIONAL == 0 {
                return Err(self.refuse(ErrorKind::RestFieldNotOptional, whole, name.0));
            }
            self.w.pats.overlaps.push(name.0);
        }
        let count = self.w.pats.overlaps.len() - first - 1;
        if count == 0 {
            self.w.pats.overlaps.truncate(first);
        } else {
            self.w.pats.overlaps[first] = count as u32;
            self.warn(WarningKind::RestOverlap, whole, first as u32);
            // OCaml says it again where a case is typed again (decision 345).
            return Err(Stop::Declined(Declined::RestOverlap));
        }
        Ok(())
    }

    /// The position of field `at` of those written. O(1).
    fn written_position(&mut self, matched: Matched, at: usize) -> u32 {
        self.label_position(self.w.values[matched.slots + 2 * at])
    }

    /// A type to unify the records of labels with: a constructor's arguments under a node
    /// of the current level, so that a generic one stays generic. O(arguments).
    fn at_level(&mut self, ty: Ty) -> Ty {
        let node = self.node_of(ty);
        if node.tag() != CONSTR {
            return ty;
        }
        let first = node.b as usize + 1;
        let arguments = self.annot.c.g.lists[first..first + node.arity() as usize].to_vec();
        constructor(&mut self.annot.c.g, node.a, &arguments)
    }

    /// The type of a field of `record`, a polymorphic one as it is declared: two of
    /// them are unified as such. `Err(())` is a clash. One instance, one unification.
    #[allow(clippy::type_complexity)]
    fn field_type(
        &mut self,
        owner: u32,
        position: u32,
        record: Ty,
    ) -> Result<Result<Ty, ()>, Stop> {
        let member = self.member(owner, position)?;
        let row = self.decls.members[member as usize];
        let argument = self.decls.types[row.types as usize];
        let mut copies = std::mem::take(&mut self.decls.uses.copies);
        copies.clear();
        let c = &mut *self.annot.c;
        let result = c.instance_constructor(&[argument], row.result, &mut copies);
        let ty = copies[0];
        self.decls.uses.copies = copies;
        Ok(self
            .annot
            .c
            .unify(result, record)
            .map(|()| ty)
            .map_err(|_clash| ()))
    }

    /// `Record_array`. O(1).
    fn is_array(&self, owner: u32) -> bool {
        let row = self.decls.row_of(self.declared_type(owner));
        if row.kind != NOT_LOCAL {
            return row.flags & RECORD_ARRAY != 0;
        }
        let row = self.annot.st.foreign.rows[self.known_members(owner).row as usize];
        let segment = &*self.annot.scopes.units[row.unit as usize].segment;
        let at = segment.signature.type_details[row.declaration as usize].representation;
        let representation = segment.signature.record_representations[at as usize];
        representation == RecordRepresentationRow::Array
    }

    /// `Record_runtime.declaration_name` of a field: what `@as` gives, else its name.
    /// Of another unit O(1) and a hash; of this one the cost of `Decls::runtime_name`.
    fn runtime_name(&mut self, owner: u32, position: u32) -> Name {
        let run = self.members_of(owner);
        if run.row == NONE {
            let declared = self.known_members(self.declared_type(owner));
            return self.decls.runtime_name(declared.first + position);
        }
        let row = self.annot.st.foreign.rows[run.row as usize];
        let scopes = &mut *self.annot.scopes;
        let segment = &*scopes.units[row.unit as usize].segment;
        let first = segment.type_declarations[row.declaration as usize].members;
        let label = segment.members[(first + position) as usize].args;
        let name = segment.signature.labels[label as usize].runtime_name;
        if name != NONE {
            return scopes.names.intern(segment.text(name));
        }
        self.member_name(owner, position)
    }
}
