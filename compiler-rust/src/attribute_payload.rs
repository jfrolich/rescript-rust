//! What a checker keeps of the payload of an attribute, and the one reader of
//! it from the parse tree. `L` is how the caller keeps a location: an
//! attribute read by two checkers is read by the same code.

use crate::binary_ast::marshal::MarshalFragment;
use crate::parse_arena::{LocIdx, ParseArena};
use crate::parser::ast;
use serde::{Deserialize, Serialize};

/// Attribute payload.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum AttributePayload<L> {
    /// Empty payload
    Empty,
    /// String payload
    Str(String),
    /// Integer payload
    Int(i64),
    /// Unparsed integer payload from source attributes.
    IntLiteral(String),
    /// Float payload
    Float(String),
    /// BigInt payload
    BigInt(String),
    /// Boolean payload
    Bool(bool),
    /// Identifier payload
    Ident(String),
    /// Record-form `@deprecated({reason, migrate})` payload with optional
    /// migration metadata (the plain string form is `Str`).
    Deprecated {
        /// The first `reason` field that is a semantic string
        /// (builtin_attributes.ml:72-78 `List.find_map`): `Ok(None)` when
        /// there is none, which `deprecated_of_attrs_with_migrate` reads as
        /// not deprecated; `Err` the location of a template with an invalid
        /// escape met first, where reading it raises.
        reason: Result<Option<String>, L>,
        /// Whether the migration can be applied automatically.
        can_be_automigrated: bool,
        /// The `migrate` template expression, marshalled in the current
        /// parsetree layout (`Cmt_utils.deprecated_used.migration_template`).
        migrate: Option<MarshalFragment>,
        /// The `migrateInPipeChain` template expression, marshalled likewise.
        migrate_in_pipe_chain: Option<MarshalFragment>,
    },
    /// Structure payload (list of string pairs)
    Structure(Vec<(String, String)>),
    /// A string payload that is not a bare string constant but that
    /// `Ast_payload.semantic_string_of_payload` reads: one in braces, or a
    /// backquoted string without interpolation.
    SemanticString(Box<SemanticStringPayload<L>>),
    /// A tuple of string constants, such as the `("./module", "Name")` of
    /// `@genType.import`, which genType reads back from a stored signature
    /// (compiler/gentype/annotation.ml:136-148).
    StrTuple(Vec<String>),
}

/// The expression of an [`AttributePayload::SemanticString`]: `braces`
/// `Pexp_braces` around a string constant, or around `Pexp_template
/// {source_segments = [_]; values = []}` when `template`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SemanticStringPayload<L> {
    /// `Ast_payload.semantic_string_of_expression`: what JavaScript
    /// evaluates the string to; or, for a backquoted string with an invalid
    /// escape (only a PPX makes one: the parser rejects them), the
    /// template's `pexp_loc`, where reading it raises "Invalid string escape
    /// sequence" (compiler/ml/ast_payload.ml:39-51).
    pub semantic: Result<String, L>,
    /// The `Pexp_braces` around it.
    pub braces: u32,
    /// A backquoted string rather than a string constant.
    pub template: bool,
}

/// The payload of `attribute`; `loc` is called for a string that does not
/// decode and for nothing else. O(the payload), one allocation a string kept.
pub fn read<L>(
    arena: &ParseArena,
    (name, payload): &ast::Attribute,
    loc: impl Fn(LocIdx) -> L,
) -> AttributePayload<L> {
    let attr_name = arena.get_string(name.txt);
    match payload {
        ast::Payload::PStr(items) => {
            if attr_name == "deprecated"
                && let Some(payload) = deprecated_payload(arena, &loc, items)
            {
                return payload;
            }
            // OCaml's Lambda.find_name: extract string from @as("name") payloads.
            // PStr with a single Pstr_eval(Pexp_constant(String(value, _)), _) → Str(value)
            if let [item] = items.as_slice() {
                if let ast::StructureItemDesc::Pstr_eval(eval_box) = &item.pstr_desc {
                    let (expr_idx, _attrs) = eval_box.as_ref();
                    let expr = arena.get_expanded_expr(*expr_idx);
                    if let Some(payload) = semantic_string_payload(arena, &loc, expr) {
                        AttributePayload::SemanticString(Box::new(payload))
                    } else if let ast::ExpressionDesc::Pexp_constant(c) = &expr.pexp_desc {
                        match c {
                            ast::Constant::String(value) => {
                                AttributePayload::Str(value.semantic(arena).to_string())
                            }
                            ast::Constant::Integer(value, suffix) => match suffix {
                                Some('n') => {
                                    AttributePayload::BigInt(arena.get_string(*value).to_string())
                                }
                                Some(_) => AttributePayload::Structure(vec![]),
                                None => AttributePayload::IntLiteral(
                                    arena.get_string(*value).to_string(),
                                ),
                            },
                            ast::Constant::Float(value, _) => {
                                AttributePayload::Float(arena.get_string(*value).to_string())
                            }
                            _ => AttributePayload::Structure(vec![]),
                        }
                    } else if let ast::ExpressionDesc::Pexp_ident(lid) = &expr.pexp_desc {
                        // @as(undefined), @as(null) — identifier payloads
                        let name = arena.lident_last(lid.txt);
                        match name {
                            "true" => AttributePayload::Bool(true),
                            "false" => AttributePayload::Bool(false),
                            _ => AttributePayload::Ident(name.to_string()),
                        }
                    } else if let ast::ExpressionDesc::Pexp_tuple(elements) = &expr.pexp_desc
                        && let Some(strings) = arena
                            .expr_list(*elements)
                            .iter()
                            .map(
                                |element| match &arena.get_expanded_expr(*element).pexp_desc {
                                    ast::ExpressionDesc::Pexp_constant(ast::Constant::String(
                                        value,
                                    )) => Some(value.semantic(arena).to_string()),
                                    _ => None,
                                },
                            )
                            .collect::<Option<Vec<_>>>()
                    {
                        AttributePayload::StrTuple(strings)
                    } else if let ast::ExpressionDesc::Pexp_construct(lid, args) = &expr.pexp_desc
                        && args.txt.is_empty()
                    {
                        match arena.lident_last(lid.txt) {
                            "true" => AttributePayload::Bool(true),
                            "false" => AttributePayload::Bool(false),
                            _ => AttributePayload::Structure(vec![]),
                        }
                    } else {
                        AttributePayload::Structure(vec![])
                    }
                } else {
                    AttributePayload::Structure(vec![])
                }
            } else {
                AttributePayload::Structure(vec![])
            }
        }
        ast::Payload::PSig(_) => AttributePayload::Structure(vec![]),
        ast::Payload::PTyp(_) => AttributePayload::Ident("<core_type>".into()),
        ast::Payload::PPat(_) => AttributePayload::Ident("<pattern>".into()),
    }
}

/// A payload expression that `Ast_payload.semantic_string_of_expression`
/// reads (compiler/ml/ast_payload.ml:39-51) other than a bare string
/// constant: braces around a string, or a backquoted string without
/// interpolation.
fn semantic_string_payload<L>(
    arena: &ParseArena,
    loc: impl Fn(LocIdx) -> L,
    expr: &ast::Expression,
) -> Option<SemanticStringPayload<L>> {
    let mut braces = 0;
    let mut inner = expr;
    while let ast::ExpressionDesc::Pexp_braces(b) = &inner.pexp_desc {
        braces += 1;
        inner = arena.get_expanded_expr(b.expr);
    }
    let template = matches!(inner.pexp_desc, ast::ExpressionDesc::Pexp_template(_));
    if braces == 0 && !template {
        return None;
    }
    // The parser rejects an invalid escape, but a PPX's template reaches
    // here undecoded; readers raise on it.
    let semantic = match crate::ast_payload::semantic_string_of_expression(arena, inner) {
        Ok(semantic) => Ok(semantic?),
        Err(error) => Err(loc(error.loc)),
    };
    Some(SemanticStringPayload {
        semantic,
        braces,
        template,
    })
}

fn deprecated_payload<L>(
    arena: &ParseArena,
    loc: impl Fn(LocIdx) -> L,
    items: &[ast::StructureItem],
) -> Option<AttributePayload<L>> {
    let [item] = items else {
        return None;
    };
    let ast::StructureItemDesc::Pstr_eval(eval_box) = &item.pstr_desc else {
        return None;
    };
    let (expr_idx, _attrs) = eval_box.as_ref();
    // builtin_attributes.ml: `Ast_payload.unwrap_payload_expression payload`.
    let expr = crate::ast_payload::unwrap_braces(arena, arena.get_expanded_expr(*expr_idx));

    // The plain `string_of_payload` form (builtin_attributes.ml
    // `string_of_payload`); `Deprecated` is kept for the record form. A
    // template that does not decode is left to the general payload, a
    // `SemanticString` keeping the location its readers raise at.
    match crate::ast_payload::semantic_string_of_expression(arena, expr) {
        Ok(Some(reason)) => return Some(AttributePayload::Str(reason)),
        Ok(None) => {}
        Err(_) => return None,
    }
    match &expr.pexp_desc {
        ast::ExpressionDesc::Pexp_constant(_) => None,
        ast::ExpressionDesc::Pexp_record(record) => {
            let fields = arena.expr_field_list(record.0);
            let mut reason = Ok(None);
            let mut can_be_automigrated = false;
            let mut migrate = None;
            let mut migrate_in_pipe_chain = None;
            // builtin_attributes.ml:82-124 `deprecated_of_attrs_with_migrate`
            // keeps the template expressions for `Cmt_utils.deprecated_used`.
            let marshal_template = |expr_idx| {
                let mut writer = crate::binary_ast::MarshalWriter::new();
                writer.set_arena(arena);
                crate::binary_ast::Marshal::marshal(arena.get_expanded_expr(expr_idx), &mut writer);
                writer.fragment()
            };
            for field in fields {
                // builtin_attributes.ml:75-96 match `Lident` field names.
                let is_field = |name| arena.is_lident(field.lid.txt, name);
                if is_field("reason") && matches!(reason, Ok(None)) {
                    // builtin_attributes.ml:72-78: the first `reason` field
                    // that is a string; reading one raises on a template
                    // with an invalid escape.
                    let field_expr = arena.get_expanded_expr(field.expr);
                    reason = crate::ast_payload::semantic_string_of_expression(arena, field_expr)
                        .map_err(|error| loc(error.loc));
                } else if is_field("migrate") {
                    can_be_automigrated = true;
                    if migrate.is_none() {
                        migrate = Some(marshal_template(field.expr));
                    }
                } else if is_field("migrateInPipeChain") {
                    can_be_automigrated = true;
                    if migrate_in_pipe_chain.is_none() {
                        migrate_in_pipe_chain = Some(marshal_template(field.expr));
                    }
                }
            }
            Some(AttributePayload::Deprecated {
                reason,
                can_be_automigrated,
                migrate,
                migrate_in_pipe_chain,
            })
        }
        _ => None,
    }
}
