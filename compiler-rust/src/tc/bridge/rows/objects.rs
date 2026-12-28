//! Objects: the literal and an object type as it is written, which GenType reads (R5c,
//! CHECKER_REWRITE.md 10.24, decisions 166 and 177). The conversion of the type is
//! `Types::object`.

use super::builder::Builder;
use crate::parse_arena::{LocIdx, Located};
use crate::parser::ast::{Attributes, Label, Loc, ObjectField as Field};
use crate::types::type_expr::TypeDesc;
use crate::types::typedtree::{
    EnvRef, ExpressionDesc, ObjectField, ObjectFieldDesc, TCoreTypeIdx, TExprIdx, TypedCoreType,
    TypedCoreTypeDesc,
};

/// The name of a field, at its place. O(1) and the name.
pub(super) fn name(label: &Loc<Label>) -> Loc<String> {
    Loc {
        txt: label.txt.to_string(),
        loc: label.loc,
    }
}

impl Builder<'_, '_> {
    /// `Pexp_object_literal` (compiler/ml/typecore.ml:3634-3673), whose values are `made`: every
    /// field in the order written, also those of one name. 1 step a field.
    pub(super) fn object(
        &mut self,
        fields: &[(Loc<Label>, crate::parse_arena::ExprIdx)],
        made: &[TExprIdx],
    ) -> ExpressionDesc {
        let fields = fields.iter().zip(made).map(|((label, _), &value)| {
            #[cfg(test)]
            crate::tc::steps::tick();
            (name(label), value)
        });
        ExpressionDesc::Texp_object_literal(fields.collect())
    }

    /// An item of an object type (typetexp.ml:612-655), whose type is `made`. 1 step.
    pub(super) fn written_field(&mut self, field: &Field, made: TCoreTypeIdx) -> ObjectField {
        #[cfg(test)]
        crate::tc::steps::tick();
        let of = self.typed.core_type(made);
        let (loc, ty) = (of.ctyp_loc, of.ctyp_type);
        match field {
            Field::Otag(label, attributes, _) => {
                let polymorphic = matches!(of.ctyp_desc, TypedCoreTypeDesc::Ttyp_poly(..));
                let made = match polymorphic {
                    true => made,
                    false => self.without_binder(made, loc, ty),
                };
                let name = Located {
                    txt: self.parsed.get_string(label.txt).to_string(),
                    loc: label.loc,
                };
                ObjectField {
                    of_desc: ObjectFieldDesc::OTtag(name, made),
                    of_loc: label.loc,
                    of_attributes: attributes.clone(),
                }
            }
            Field::Oinherit(_) => ObjectField {
                of_desc: ObjectFieldDesc::OTinherit(made),
                of_loc: loc,
                of_attributes: Attributes::EMPTY,
            },
        }
    }

    /// `Typ.force_poly` (compiler/ml/typetexp.ml:590-591) of a type written without a binder.
    /// O(1).
    fn without_binder(
        &mut self,
        body: TCoreTypeIdx,
        loc: LocIdx,
        ty: crate::types::type_expr::TypeExprRef,
    ) -> TCoreTypeIdx {
        let vars = self.ctx.new_type_list(&[]);
        let ty = self.ctx.new_type(TypeDesc::Tpoly { body: ty, vars });
        self.typed.push_core_type(TypedCoreType {
            ctyp_desc: TypedCoreTypeDesc::Ttyp_poly(Vec::new(), body),
            ctyp_type: ty,
            ctyp_env: EnvRef::NONE,
            ctyp_loc: loc,
            ctyp_attributes: Attributes::EMPTY,
        })
    }
}
