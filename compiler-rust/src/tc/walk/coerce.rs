//! `(e :> t)` (CHECKER_REWRITE.md, "R6b as designed", decision 150).

use super::super::graph::{NONE, Ty};
use super::super::{Declined, Stop};
use super::{ErrorKind, Flow, FrameKind, Typed, Walk, Walker};
use crate::parse_arena::{CoreTypeIdx, ExprIdx};
use crate::parser::ast::ExpressionDesc;

impl<'a> Walker<'a> {
    /// `Pexp_coerce` (compiler/ml/typecore.ml:3565-3574) up to its source: the
    /// target first, then the source a level up, which is told nothing.
    ///
    /// Slot: the target. Cost: that of the annotation.
    pub(super) fn enter_coercion(
        &mut self,
        node: ExprIdx,
        source: ExprIdx,
        target: CoreTypeIdx,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let target = self.annot.transl_simple_type_delayed(target)?;
        self.push_frame(node, FrameKind::Coercion, walk);
        self.w.values.push(target.0);
        self.annot.c.g.begin_def();
        Ok(self.child(source, walk.infer()))
    }

    /// The source is typed (3575-3633). When a part of its type is older than the
    /// coercion, it is first unified with the target made as large as it can be
    /// (`enlarge_type`), which teaches a variable what the target knows; when that
    /// fails, and for any other source, the source is to be a subtype. Only the
    /// target goes on. A clash with what is expected stands at the coercion.
    ///
    /// Cost: 1 step a node of the source's type, up to the first old one; its
    /// lowering; `Checker::enlarge_type` and a unification, taken back when it
    /// fails; `Checker::subtype` and what it makes unified; one unification.
    pub(super) fn resume_coercion(&mut self, source: Typed) -> Result<Flow, Stop> {
        let arena = self.annot.arena;
        let node = self.w.frames.last().expect("a frame is open").node;
        let ExpressionDesc::Pexp_coerce(coerce) = &arena.get_expanded_expr(node).pexp_desc else {
            unreachable!("a coercion");
        };
        let target = Ty(self.w.values.pop().expect("the target"));
        let frame = self.pop_frame();
        self.annot.c.g.end_def();
        let level = self.annot.c.g.level;
        let general = self.annot.c.generalizable(source.ty, level);
        self.lower(coerce.0, source.ty)?;
        if general || !self.enlarges(source.ty, target) {
            let loc = self.location(node);
            self.is_subtype(loc, source.ty, target)?;
        }
        let flags = source.flags;
        self.result(node, frame.walk, Typed { ty: target, flags }, NONE)
    }

    /// The first way of a coercion (3594-3604): whether `source` is one type with
    /// the enlarged `target`. When not, nothing was unified.
    fn enlarges(&mut self, source: Ty, target: Ty) -> bool {
        let c = &mut *self.annot.c;
        let token = c.g.speculate();
        let (large, _) = c.enlarge_type(target);
        let fits = c.unify(source, large).is_ok();
        match fits {
            true => c.g.keep(token),
            false => c.restore(token),
        }
        fits
    }

    /// The second way (3606-3613), and what `...t` asks of its type (745-748):
    /// `Not_subtype` at `loc`. `Checker::subtype` and what it makes unified.
    pub(in super::super) fn is_subtype(&mut self, loc: u32, source: Ty, target: Ty) -> Result<(), Stop> {
        let c = &mut *self.annot.c;
        let coercion = &mut self.w.coercion;
        let result = c.subtype(source, target, coercion);
        // Two tuples of different lengths are refused whatever else is asked.
        if result.is_ok() && c.undecided {
            return Err(Stop::Declined(Declined::Coercion));
        }
        if result.and_then(|()| c.force_subtype(coercion)).is_err() {
            return Err(self.refuse(ErrorKind::NotSubtype, loc, NONE));
        }
        Ok(())
    }
}
