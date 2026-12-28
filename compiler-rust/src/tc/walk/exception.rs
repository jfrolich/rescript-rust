//! Exceptions: declared, rebound and local (CHECKER_REWRITE.md 10.22, decisions
//! 129 and 130). (R5b-6)

use super::super::decl::{DeprecatedException, MEMBER_ARGS_SHIFT, MEMBER_WARNS, OPEN};
use super::super::graph::NONE;
use super::super::report::reason_of;
use super::super::scope::Binder;
use super::super::{Declined, Stop};
use super::attributes::Messages;
use super::{ErrorKind, Flow, FrameKind, Typed, Walk, Walker};
use crate::parse_arena::{ExprIdx, LidentIdx};
use crate::parser::ast::{
    ConstructorArguments, ExpressionDesc, ExtensionConstructor, ExtensionConstructorKind, Loc,
};

impl<'a> Walker<'a> {
    /// `transl_exception` (compiler/ml/typedecl.ml:1898-1918) without the binding:
    /// the member row of the exception. The type variables named before are
    /// forgotten (1899), and the ones its arguments name must be known, so `'a` and
    /// `_` are errors there; a row or an object that is open has one without a name
    /// (1909). An inline record declines (R6e), and a stated result (R6c).
    ///
    /// The scope of its attributes is around all of it (1797).
    ///
    /// Cost: 1 step an argument, its annotation's and its generalization; of
    /// `exception F = E` [`Walker::rebound`].
    fn exception(&mut self, declared: &ExtensionConstructor) -> Result<u32, Stop> {
        self.annot
            .open_warnings(&declared.pext_attributes, Messages::Say)?;
        let member = self.exception_member(declared)?;
        self.annot.close_warnings(&declared.pext_attributes);
        Ok(member)
    }

    /// [`Walker::exception`] in the scope of its warnings.
    fn exception_member(&mut self, declared: &ExtensionConstructor) -> Result<u32, Stop> {
        let level = self.annot.c.g.level;
        self.annot.st.vars.reset(level);
        let (types, len) = match &declared.pext_kind {
            ExtensionConstructorKind::Pext_rebind(lid) => {
                let member = self.rebound(lid)?;
                // Its own instance of the types (typedecl.ml:1704, 1898-1918).
                let row = self.decls.members[member as usize];
                let types = self.decls.types.len();
                let mut copies = std::mem::take(&mut self.decls.uses.copies);
                copies.clear();
                self.annot.c.g.begin_def();
                let arguments = &self.decls.types[row.types()];
                (self.annot.c).instance_constructor(arguments, row.result, &mut copies);
                self.annot.c.g.end_def();
                for ty in copies.drain(..) {
                    #[cfg(test)]
                    super::super::steps::tick();
                    self.annot.c.generalize(ty);
                    self.decls.types.push(ty);
                }
                self.decls.uses.copies = copies;
                let len = self.decls.types.len() - types;
                let exception = self.exception_row(declared, types as u32, len)?;
                self.w.rows.rebinds.push([exception, member, lid.loc.0]);
                return Ok(exception);
            }
            ExtensionConstructorKind::Pext_decl(_, Some(_)) => {
                return Err(Stop::Declined(Declined::GadtMatch));
            }
            ExtensionConstructorKind::Pext_decl(ConstructorArguments::Pcstr_record(_), None) => {
                return Err(Stop::Declined(Declined::InlineRecord));
            }
            ExtensionConstructorKind::Pext_decl(
                ConstructorArguments::Pcstr_tuple(arguments),
                None,
            ) => {
                if u16::try_from(arguments.len()).is_err() {
                    return Err(Stop::Declined(Declined::Arity));
                }
                let types = self.decls.types.len();
                self.annot.c.g.begin_def();
                for &argument in arguments {
                    #[cfg(test)]
                    super::super::steps::tick();
                    let ty = self.annot.transl_simple_type(argument, true);
                    let ty = self.annotated(ty)?;
                    self.decls.types.push(ty);
                }
                self.annot.c.g.end_def();
                for &ty in &self.decls.types[types..] {
                    self.annot.c.generalize(ty);
                }
                if !self
                    .decls
                    .no_variable(self.annot.c, &self.annot.st.foreign, types)?
                {
                    let kind = ErrorKind::UnboundVariableInExtension;
                    return Err(self.refuse(kind, declared.pext_loc.0, NONE));
                }
                (types as u32, arguments.len())
            }
        };
        self.exception_row(declared, types, len)
    }

    /// The row of an exception whose `len` types start at `types`. An attribute is
    /// its own: `F` of `exception F = E` has none of `E`'s. A `@deprecated` that is a
    /// record without a `reason` does not warn (`deprecated_of_attrs_with_migrate`,
    /// compiler/ml/builtin_attributes.ml:68-112). O(attributes) and the payload.
    fn exception_row(
        &mut self,
        declared: &ExtensionConstructor,
        types: u32,
        len: usize,
    ) -> Result<u32, Stop> {
        let arena = self.annot.arena;
        let mut flags = (len as u32) << MEMBER_ARGS_SHIFT;
        for (attribute, _) in &declared.pext_attributes {
            flags |= super::super::foreign::attribute_flag(arena.get_string(attribute.txt));
        }
        let name = self.name(declared.pext_name.txt);
        let member = self.decls.exception(name, types, flags);
        if flags & MEMBER_WARNS != 0 {
            match reason_of(arena, &declared.pext_attributes)? {
                Some((text, migrates)) => {
                    let row = DeprecatedException {
                        member,
                        text,
                        migrates,
                    };
                    self.decls.deprecated_exceptions.push(row);
                }
                None => self.decls.members[member as usize].flags &= !MEMBER_WARNS,
            }
        }
        Ok(member)
    }

    /// `Pext_rebind` (typedecl.ml:1697-1772): the exception the path names, which is
    /// then built. The first constructor of the name is taken, whatever its type;
    /// one that is no exception is `Rebind_wrong_type`. It does not warn when it is
    /// deprecated (`find_constructor`, compiler/ml/typetexp.ml:109).
    fn rebound(&mut self, lid: &Loc<LidentIdx>) -> Result<u32, Stop> {
        let chosen = self.first_constructor(lid)?;
        if self.members_of(chosen.owner).kind != OPEN {
            return Err(self.refuse(ErrorKind::RebindWrongType, lid.loc.0, NONE));
        }
        self.member(chosen.owner, chosen.position)
    }

    /// The exception `member` enters the current scope, armed for warning 38 at the
    /// declaration (`store_extension`, compiler/ml/env.ml:1853-1869) unless it stands
    /// in an interface or was not written. 4 steps.
    fn bind_exception(
        &mut self,
        declared: &ExtensionConstructor,
        member: u32,
        arms: bool,
    ) -> Binder {
        let name = self.decls.members[member as usize].name;
        let loc = declared.pext_loc;
        let binder = self.annot.scopes.bind_extension(name, member, loc.0);
        if arms && !self.annot.arena.loc_ghost(loc) {
            self.annot.scopes.arm(binder);
        }
        self.set_environment();
        binder
    }

    /// `exception E(..)` as an item: its binder, whose payload is its member row. `arms`: it is one of an
    /// implementation.
    pub fn exception_item(
        &mut self,
        declared: &ExtensionConstructor,
        arms: bool,
    ) -> Result<Binder, Stop> {
        let level = self.annot.c.g.level;
        let result = self.exception(declared);
        self.annot.c.g.level = level;
        let member = result?;
        Ok(self.bind_exception(declared, member, arms))
    }

    /// `Pexp_letexception` (compiler/ml/typecore.ml:3762-3773): the exception is in
    /// scope in the expression below. [`Walker::exception`], and 2 steps for each
    /// of its two keys, bound and taken back.
    pub(super) fn enter_let_exception(
        &mut self,
        node: ExprIdx,
        declared: &'a ExtensionConstructor,
        below: ExprIdx,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let member = self.exception(declared)?;
        self.push_frame(node, FrameKind::LetException, walk);
        self.w.frames.last_mut().expect("just pushed").state = member;
        self.annot.scopes.enter();
        self.bind_exception(declared, member, true);
        Ok(self.child(below, walk.expect(walk.expected)))
    }

    /// The expression below is typed. A local exception is expansive (the last case
    /// of `is_nonexpansive`, 2133).
    pub(super) fn resume_let_exception(&mut self, below: Typed) -> Flow {
        self.leave_scope();
        let frame = self.pop_frame();
        debug_assert!(matches!(
            self.annot.arena.get_expanded_expr(frame.node).pexp_desc,
            ExpressionDesc::Pexp_letexception(_)
        ));
        let typed = Typed { flags: 0, ..below };
        self.done(frame.node, typed, frame.state)
    }
}
