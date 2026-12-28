//! The types of a declaration and of an external as they are written, which GenType reads (R5c,
//! CHECKER_REWRITE.md 10.24, decision 177): names of variables, aliases, labels and
//! attributes from the syntax, the path of a constructor from the row the annotation walk
//! left where it resolved it.

use super::super::super::graph::NONE;
use super::super::super::walk::typetexp::arrow_params;
use super::super::forms::{Written, asked, written};
use super::builder::Builder;
use crate::parse_arena::{CoreTypeIdx, Located, StrIdx};
use crate::parser::ast::{self, RowField};
use crate::types::typecore::convert_arg_label_for_ctx;
use crate::types::typedtree::{
    ArrowArg, EnvRef, RowFieldDesc, RowFieldType, TCoreTypeIdx, TypedCoreType, TypedCoreTypeDesc,
};

/// A step of the loop.
#[derive(Clone, Copy)]
enum Task {
    Open(CoreTypeIdx),
    /// Its children are the last of the types made.
    Close(CoreTypeIdx),
}

impl Builder<'_, '_> {
    /// The parameters of a declaration. The variances are the caller's.
    pub(super) fn written_params(&mut self, tree: &ast::TypeDeclaration) -> Vec<TCoreTypeIdx> {
        let params = tree.ptype_params.iter();
        params.map(|&(param, _)| self.written_type(param)).collect()
    }

    /// The manifest of a declaration.
    pub(super) fn written_manifest(&mut self, tree: &ast::TypeDeclaration) -> Option<TCoreTypeIdx> {
        tree.ptype_manifest.map(|root| self.written_type(root))
    }

    /// The type written at `root`, as `transl_type_aux` (typetexp.ml:281-588) gives it.
    /// 1 step a node, and `Types::convert` of its type. A loop, no recursion.
    pub(super) fn written_type(&mut self, root: CoreTypeIdx) -> TCoreTypeIdx {
        let parsed = self.parsed;
        let mut tasks = vec![Task::Open(root)];
        let mut made: Vec<TCoreTypeIdx> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Open(node) => {
                    #[cfg(test)]
                    crate::tc::steps::tick();
                    tasks.push(Task::Close(node));
                    let first = tasks.len();
                    match asked(written(&parsed.get_core_type(node).ptyp_desc)) {
                        Written::Variable(_) => {}
                        Written::Arrow(params, result) => {
                            let params = arrow_params(parsed, params);
                            tasks.extend(params.iter().map(|param| Task::Open(param.typ)));
                            tasks.push(Task::Open(result));
                        }
                        Written::Tuple(parts) | Written::Constructor(_, parts) => {
                            tasks.extend(
                                parsed.type_list(parts).iter().map(|&part| Task::Open(part)),
                            );
                        }
                        Written::Alias(body, _) | Written::Poly(_, body) => {
                            tasks.push(Task::Open(body));
                        }
                        Written::Variant(fields, ..) => {
                            for field in fields {
                                match field {
                                    RowField::Rtag(_, _, _, groups) => {
                                        let types = groups.iter().flat_map(|group| &group.txt);
                                        tasks.extend(types.map(|&part| Task::Open(part)));
                                    }
                                    RowField::Rinherit(part) => tasks.push(Task::Open(*part)),
                                }
                            }
                        }
                    }
                    tasks[first..].reverse();
                }
                Task::Close(node) => {
                    let core = parsed.get_core_type(node);
                    let desc = self.written_desc(node, &core.ptyp_desc, &mut made);
                    let ty = self.held.annotations[node.0 as usize].ty;
                    let ty = self.types.convert(ty);
                    made.push(self.typed.push_core_type(TypedCoreType {
                        ctyp_desc: desc,
                        ctyp_type: ty,
                        ctyp_env: EnvRef::NONE,
                        ctyp_loc: core.ptyp_loc,
                        ctyp_attributes: core.ptyp_attributes.clone(),
                    }));
                }
            }
        }
        made.pop().expect("the root is made")
    }

    /// The description of `node`, whose children are taken from the end of `made`.
    fn written_desc(
        &mut self,
        node: CoreTypeIdx,
        desc: &ast::CoreTypeDesc,
        made: &mut Vec<TCoreTypeIdx>,
    ) -> TypedCoreTypeDesc {
        let parsed = self.parsed;
        let text = |name: StrIdx| parsed.get_string(name).to_string();
        match asked(written(desc)) {
            Written::Variable(name) => TypedCoreTypeDesc::Ttyp_var(name.map(text)),
            Written::Arrow(params, _) => {
                let params = arrow_params(parsed, params);
                let result = made.pop().expect("the result");
                let types = made.drain(made.len() - params.len()..);
                let args = params.iter().zip(types).map(|(param, typ)| ArrowArg {
                    attrs: param.attrs.clone(),
                    lbl: convert_arg_label_for_ctx(&param.lbl, parsed, self.ctx),
                    // Without the `option` of an optional parameter, as today's.
                    typ,
                });
                TypedCoreTypeDesc::Ttyp_arrow(args.collect(), result)
            }
            Written::Tuple(parts) => {
                let first = made.len() - parsed.type_list(parts).len();
                let types = self.typed.push_core_type_list(&made[first..]);
                made.truncate(first);
                TypedCoreTypeDesc::Ttyp_tuple(types)
            }
            Written::Constructor(lid, parts) => {
                let type_index = self.held.annotations[node.0 as usize].type_index;
                debug_assert_ne!(type_index, NONE);
                let first = made.len() - parsed.type_list(parts).len();
                // One `_` stands for every argument (typetexp.ml:360-365). GenType reads
                // that it is one, so they may share the node of the last.
                if let &[any] = parsed.type_list(parts)
                    && matches!(
                        parsed.get_core_type(any).ptyp_desc,
                        ast::CoreTypeDesc::Ptyp_any
                    )
                {
                    let arity = usize::from(self.held.types.info(type_index).arity);
                    made.resize(first + arity, made[first]);
                }
                let types = self.typed.push_core_type_list(&made[first..]);
                made.truncate(first);
                let path = self.types.path(type_index);
                TypedCoreTypeDesc::Ttyp_constr(path, lid, types)
            }
            Written::Alias(_, name) => {
                let body = made.pop().expect("the body");
                TypedCoreTypeDesc::Ttyp_alias(body, name.to_string())
            }
            Written::Poly(names, _) => {
                let names = names.iter().map(|name| text(name.txt)).collect();
                TypedCoreTypeDesc::Ttyp_poly(names, made.pop().expect("the body"))
            }
            Written::Variant(fields, closed, labels) => {
                let children = fields.iter().map(|field| match field {
                    RowField::Rtag(_, _, _, groups) => {
                        groups.iter().map(|group| group.txt.len()).sum()
                    }
                    RowField::Rinherit(_) => 1,
                });
                let first = made.len() - children.sum::<usize>();
                let mut types = made.drain(first..);
                let fields = fields
                    .iter()
                    .map(|field| self.written_tag(field, &mut types));
                let fields = fields.collect();
                let labels = labels.map(|labels| labels.iter().map(|it| it.to_string()).collect());
                TypedCoreTypeDesc::Ttyp_variant(fields, closed, labels)
            }
        }
    }

    /// An item of a variant (typetexp.ml:459-501), whose types are the next of `types`. 1
    /// step a type.
    fn written_tag(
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
