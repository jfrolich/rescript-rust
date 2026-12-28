//! The tags of polymorphic variants, and the rows that are private (R5c, CHECKER_REWRITE.md
//! 10.24, decision 166): what an expression, a written type and a group of declarations have
//! in the tree and nobody wrote. The conversion of a row is `Types::variant`.

use super::builder::Builder;
use super::{core_types, declaration};
use crate::parse_arena::{LocIdx, Located};
use crate::parser::ast::{self, RowField};
use crate::types::decl::SignatureItem;
use crate::types::typedtree::{
    EnvRef, ExpressionDesc, RowFieldDesc, RowFieldType, TCoreTypeIdx, TExprIdx, TypedCoreType,
    TypedCoreTypeDesc, TypedTypeDeclaration,
};

impl<'b, 'a: 'b> Builder<'b, 'a> {
    /// Several arguments as the one tuple nobody wrote, at the parentheses. 1 step each.
    pub(super) fn tuple(&mut self, parts: &[TExprIdx], loc: LocIdx) -> TExprIdx {
        let types = parts.iter().map(|&part| {
            #[cfg(test)]
            crate::tc::steps::tick();
            self.typed.expr(part).exp_type
        });
        let ty = self.ctx.new_tuple(types.collect());
        let list = self.typed.push_expr_list(parts);
        self.node(ExpressionDesc::Texp_tuple(list), loc, ty)
    }

    /// The declaration of the `t#row` of `tree`, whose published one is `item`. 1 step a
    /// parameter.
    pub(super) fn row_type(
        &mut self,
        tree: &ast::TypeDeclaration,
        item: &SignatureItem,
        written: bool,
    ) -> TypedTypeDeclaration {
        let SignatureItem::SigType(ident, declared, _) = item else {
            unreachable!("the items of a publication are in their order")
        };
        let params = match written {
            true => self.written_params(tree),
            false => core_types(self.typed, &declared.type_params),
        };
        let variances = declared.type_variance.iter().copied();
        let head = (params.into_iter().zip(variances).collect(), None);
        let row = (*ident, &**declared);
        let typed = declaration(self.typed, self.parsed, tree, row, head, &[]);
        TypedTypeDeclaration {
            typ_name: Located {
                txt: ident.name().to_string(),
                loc: tree.ptype_name.loc,
            },
            ..typed
        }
    }
}

impl Builder<'_, '_> {
    /// An item of a variant (typetexp.ml:459-501), whose types are the next of `types`. 1
    /// step a type.
    pub(super) fn written_tag(
        &mut self,
        field: &RowField,
        types: &mut impl Iterator<Item = TCoreTypeIdx>,
    ) -> RowFieldType {
        let (label, attributes, constant, groups) = match field {
            RowField::Rtag(label, attributes, constant, groups) => {
                (label, attributes, *constant, groups)
            }
            RowField::Rinherit(node) => {
                return RowFieldType {
                    rf_desc: RowFieldDesc::Rinherit(types.next().expect("the inherited type")),
                    rf_loc: self.parsed.get_core_type(*node).ptyp_loc,
                    rf_attributes: ast::Attributes::EMPTY,
                };
            }
        };
        let mut arguments = Vec::with_capacity(groups.len());
        for group in groups {
            #[cfg(test)]
            group.txt.iter().for_each(|_| crate::tc::steps::tick());
            let parts: Vec<_> = types.by_ref().take(group.txt.len()).collect();
            arguments.push(match parts[..] {
                [one] => one,
                _ => {
                    // Several are one tuple nobody wrote, at the parentheses.
                    let of = parts
                        .iter()
                        .map(|&part| self.typed.core_type(part).ctyp_type);
                    let ty = self.ctx.new_tuple(of.collect());
                    let parts = self.typed.push_core_type_list(&parts);
                    self.typed.push_core_type(TypedCoreType {
                        ctyp_desc: TypedCoreTypeDesc::Ttyp_tuple(parts),
                        ctyp_type: ty,
                        ctyp_env: EnvRef::NONE,
                        ctyp_loc: group.loc,
                        ctyp_attributes: ast::Attributes::EMPTY,
                    })
                }
            });
        }
        let name = Located {
            txt: label.txt.to_string(),
            loc: label.loc,
        };
        let arguments = self.typed.push_core_type_list(&arguments);
        RowFieldType {
            rf_desc: RowFieldDesc::Rtag(name, constant, arguments),
            rf_loc: label.loc,
            rf_attributes: attributes.clone(),
        }
    }
}
