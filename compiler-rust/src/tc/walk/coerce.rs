//! `(e :> t)` (CHECKER_REWRITE.md, "R6b as designed", decision 150).

use super::super::Stop;
use super::super::declared::Known;
use super::super::graph::{NONE, Ty};
use super::super::scope::Binder;
use super::{ErrorKind, Flow, FrameKind, Typed, Walk, Walker};
use crate::parse_arena::{CoreTypeIdx, ExprIdx};
use crate::parser::ast::ExpressionDesc;

impl<'a> Walker<'a> {
    /// `Pexp_coerce` (compiler/ml/typecore.ml:3565-3574) up to its source: the
    /// target first, then the source a level up, which is told nothing.
    ///
    /// Slots: the target, and where its variables are that wait
    /// ([`Annot::set_aside`](super::typetexp::Annot::set_aside)). Cost: that of
    /// the annotation.
    pub(super) fn enter_coercion(
        &mut self,
        node: ExprIdx,
        source: ExprIdx,
        target: CoreTypeIdx,
        walk: Walk,
    ) -> Result<Flow, Stop> {
        let target = self.annot.transl_delayed(target);
        let target = self.annotated(target)?;
        if self.w.speculations.len() > 1 {
            // As in `Walker::leave_annotation`.
            self.used_in_first_attempt(Binder(0), target);
        }
        let waiting = self.annot.set_aside();
        self.push_frame(node, FrameKind::Coercion, walk);
        self.w.values.extend_from_slice(&[target.0, waiting]);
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
        let frame = *self.w.frames.last().expect("a frame is open");
        let base = frame.base as usize;
        let (target, waiting) = (Ty(self.w.values[base]), self.w.values[base + 1]);
        self.pop_frame();
        self.annot.c.g.end_def();
        let level = self.annot.c.g.level;
        let general = self.annot.c.generalizable(source.ty, level);
        self.lower(coerce.0, source.ty)?;
        if general || !self.enlarges(source.ty, target, waiting)? {
            let loc = self.location(node);
            self.is_subtype(loc, source.ty, target, Some(waiting))?;
        }
        self.annot.drop_aside(waiting);
        let flags = source.flags;
        self.result(node, frame.walk, Typed { ty: target, flags }, NONE)
    }

    /// The first way of a coercion (3594-3604): whether `source` is one type with
    /// the enlarged `target`. When not, nothing was unified: neither were the
    /// variables that wait from `waiting` on. One of those that does not fit is an
    /// error of the annotation, not of this way.
    fn enlarges(&mut self, source: Ty, target: Ty, waiting: u32) -> Result<bool, Stop> {
        let token = self.annot.c.g.speculate();
        let (large, _) = self.annot.c.enlarge_type(target);
        let forced = self.annot.force_aside(waiting);
        let fits = forced.is_ok() && self.annot.c.unify(source, large).is_ok();
        match fits {
            true => self.annot.c.g.keep(token),
            false => self.annot.c.restore(token),
        }
        self.annotated(forced)?;
        Ok(fits)
    }

    /// The second way (3606-3613), and what `...t` asks of its type (745-748):
    /// `Not_subtype` at `loc`. `Checker::subtype`, for a coercion the variables of the
    /// target that wait from `waiting` on, then what the first makes unified.
    pub(in super::super) fn is_subtype(
        &mut self,
        loc: u32,
        source: Ty,
        target: Ty,
        waiting: Option<u32>,
    ) -> Result<(), Stop> {
        let c = &mut *self.annot.c;
        let mut declared = Known {
            decls: &mut self.decls,
            scopes: &mut *self.annot.scopes,
            st: &mut *self.annot.st,
            units: &mut *self.annot.units,
            arena: self.annot.arena,
            places: &mut self.w.places,
            stopped: None,
        };
        let result = c.subtype(source, target, &mut self.w.coercion, &mut declared);
        if let Some(stop) = declared.stopped {
            return Err(stop);
        }
        // Two tuples of different lengths are refused whatever else is asked.
        if result.is_err() {
            return Err(self.refuse(ErrorKind::NotSubtype, loc, NONE));
        }
        if let Some(waiting) = waiting {
            let forced = self.annot.force_aside(waiting);
            self.annotated(forced)?;
        }
        if self.annot.c.force_subtype(&self.w.coercion).is_err() {
            return Err(self.refuse(ErrorKind::NotSubtype, loc, NONE));
        }
        Ok(())
    }
}
