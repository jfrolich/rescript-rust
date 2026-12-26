//! `@warning`, `@warnerror` and `@ppwarning` (R5b-5, CHECKER_REWRITE.md 10.22,
//! decisions 240 to 246): `Builtin_attributes.warning_scope`
//! (compiler/ml/builtin_attributes.ml:141-170). Every other attribute says nothing
//! here.

use super::super::scope::WarningKind;
use super::super::unit::{changes_warnings, changes_warnings_any};
use super::super::{Declined, Stop};
use super::typetexp::Annot;
use super::{FrameKind, Walk, Walker};
use crate::ast_payload::warning_payload;
use crate::parse_arena::{ExprIdx, ParseArena, PatIdx};
use crate::parser::ast::{Attribute, ExpressionDesc};

/// Whether `@ppwarning` speaks: OCaml's `~ppwarning`, false where it opens a scope of
/// the same attributes once more.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Messages {
    Say,
    Skip,
}

/// Whether a rewrite marked the code of a `%raw` as that of a function
/// (compiler/ml/typecore.ml:2037-2041). One comparison an attribute.
pub(super) fn marked_expansive(arena: &ParseArena, attributes: &[Attribute]) -> bool {
    let mut names = attributes
        .iter()
        .map(|(name, _)| arena.get_string(name.txt));
    names.any(|name| name == "internal.expansive")
}

impl Annot<'_> {
    /// The scope of the warnings of `attributes` is opened, the last written first.
    /// [`Annot::close_warnings`] with the same attributes closes it; after an `Err`
    /// the unit is dropped, and the next starts with its own set.
    ///
    /// One test without attributes, one comparison an attribute; one of the three costs
    /// [`Annot::warning_attribute`].
    #[inline]
    pub fn open_warnings(
        &mut self,
        attributes: &[Attribute],
        messages: Messages,
    ) -> Result<(), Stop> {
        if attributes.is_empty() || !changes_warnings_any(self.arena, attributes) {
            return Ok(());
        }
        self.scopes.warning_sets.enter();
        for attribute in attributes.iter().rev() {
            self.warning_attribute(attribute, messages)?;
        }
        Ok(())
    }

    /// The set before [`Annot::open_warnings`] of `attributes` is in force again. Its
    /// cost without one of the three.
    #[inline]
    pub fn close_warnings(&mut self, attributes: &[Attribute]) {
        if !attributes.is_empty() && changes_warnings_any(self.arena, attributes) {
            self.scopes.warning_sets.leave();
        }
    }

    /// One attribute: the set in force from now on, or a warning. 1 step, and
    /// O(its payload). A template that does not decode, which only a PPX writes,
    /// declines.
    #[cold]
    pub fn warning_attribute(
        &mut self,
        (name, payload): &Attribute,
        messages: Messages,
    ) -> Result<(), Stop> {
        let word = self.arena.get_string(name.txt);
        if !changes_warnings(word) {
            return Ok(());
        }
        #[cfg(test)]
        super::super::steps::tick();
        let text = warning_payload(self.arena, payload)
            .map_err(|_| Stop::Declined(Declined::UnreadAttribute))?;
        if word == "ppwarning" {
            if let (Some((text, loc)), Messages::Say) = (text, messages) {
                let row = self.scopes.messages.len() as u32;
                self.scopes.messages.push(text);
                self.scopes.warn(WarningKind::Preprocessor, loc.0, row, 0);
            }
            return Ok(());
        }
        let list = text.as_ref().map(|(text, _)| text.as_str());
        self.scopes
            .change_warnings(word == "warnerror", list, name.loc.0);
        Ok(())
    }
}

impl Walker<'_> {
    /// The attributes of the expression `node`, and `more`, those of a binding that was
    /// written around them (compiler/frontend/bs_builtin_ppx.ml:398). When they open a
    /// scope it has a frame of its own below that of `node`, which closes it.
    ///
    /// Declines one marked as expansive (compiler/ml/typecore.ml:2037-2041) that is no
    /// `let module`: a rewrite marks only the code of a `%raw`.
    pub(super) fn expression_attributes(
        &mut self,
        node: ExprIdx,
        attributes: &[Attribute],
        more: &[Attribute],
        walk: Walk,
    ) -> Result<(), Stop> {
        let arena = self.annot.arena;
        let described = &arena.get_expanded_expr(node).pexp_desc;
        if marked_expansive(arena, attributes)
            && !matches!(described, ExpressionDesc::Pexp_letmodule(_))
        {
            return Err(Stop::Declined(Declined::UnreadAttribute));
        }
        if !changes_warnings_any(arena, attributes) && !changes_warnings_any(arena, more) {
            return Ok(());
        }
        self.push_frame(node, FrameKind::Warnings, walk);
        self.annot.scopes.warning_sets.enter();
        for attribute in more.iter().rev().chain(attributes.iter().rev()) {
            self.annot.warning_attribute(attribute, Messages::Say)?;
        }
        Ok(())
    }

    /// The variables from `mark` on, of the pattern `node` of a parameter or of a case,
    /// are armed, under the attributes of the pattern once more
    /// (compiler/ml/typecore.ml:1977-1989).
    pub(super) fn arm_pattern(&mut self, node: PatIdx, mark: u32) -> Result<(), Stop> {
        let attributes = &self.annot.arena.get_pat(node).ppat_attributes;
        self.annot.open_warnings(attributes, Messages::Skip)?;
        self.arm_variables(mark);
        self.annot.close_warnings(attributes);
        Ok(())
    }
}
