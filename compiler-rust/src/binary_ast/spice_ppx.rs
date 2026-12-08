//! Internal Spice PPX implementation.
//!
//! This is a direct port of the OCaml ppx_spice implementation, adapted to
//! ReScript's current AST representation (arity fields, partial flags, etc.).

use std::borrow::Cow;

use crate::parse_arena::{
    CoreTypeIdx, ExprIdx, LidentIdx, LocIdx, Located, ModExprIdx, ModTypeIdx, ParseArena, PatIdx,
    PosIdx, StrIdx,
};
use crate::parser::ast::{
    ArgLabel, Attribute, Attributes, Case, ClosedFlag, Constant, ConstructorArguments,
    ConstructorDeclaration, CoreType, CoreTypeDesc, Expression, ExpressionDesc,
    ExpressionRecordField, Extension, ExtensionConstructor, ExtensionConstructorKind,
    IncludeDeclaration, IncludeDescription, JsxClosingTag, JsxContainerElement, JsxElement,
    JsxFragment, JsxProp, LabelDeclaration, ModuleBinding, ModuleDeclaration, ModuleExpr,
    ModuleExprDesc, ModuleType, ModuleTypeDeclaration, ModuleTypeDesc, ObjectField,
    OpenDescription, PackageType, Pattern, PatternDesc, PatternRecordField, Payload, PexpApply,
    PexpFun, RecFlag, RowField, SignatureItem, SignatureItemDesc, StructureItem, StructureItemDesc,
    TypeArg, TypeDeclaration, TypeExtension, TypeKind, ValueBinding, ValueDescription,
    WithConstraint, extend_cow_lifetime,
};
use crate::parser::longident::Longident;

pub(super) mod plan;
mod serde;

const ANNOTATION_NAME: &str = "spice";
const ENCODER_FUNC_SUFFIX: &str = "_encode";
const VALUE_ENCODER_FUNC_SUFFIX: &str = "_encodeJson";
const DECODER_FUNC_SUFFIX: &str = "_decode";
const ENCODER_VAR_PREFIX: &str = "encoder_";
const DECODER_VAR_PREFIX: &str = "decoder_";

#[derive(Clone, Copy, Debug)]
struct GeneratorSettings {
    do_encode: bool,
    do_decode: bool,
    /// utils.ml `generator_settings.serde`: `@spice.serde` on the type.
    serde: Option<serde::Serde>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum EncodeContext {
    Optional,
    Value,
}

#[derive(Clone, Debug)]
struct ParsedRecordField {
    name: StrIdx,
    key: Expression,
    codecs: (Option<Expression>, Option<Expression>),
    default: Option<Expression>,
    is_optional: bool,
    is_option: bool,
}

#[derive(Clone, Debug)]
struct ParsedVariantDecl {
    name: StrIdx,
    name_literal: StrIdx,
    alias: Expression,
    has_attr_as: bool,
    constr_decl: crate::parser::ast::ConstructorDeclaration,
}

#[derive(Clone, Debug)]
struct ParsedPolyvariantField {
    name: Cow<'static, str>,
    alias: Expression,
    has_attr_as: bool,
    row_field: crate::parser::ast::RowField,
}

type SpiceResult<T> = Result<T, String>;

/// utils.ml `field_var`: the variable a record field's value is bound to in
/// generated code; the prefix keeps field names such as `v` or `dict` from
/// shadowing the generated code's own variables.
fn field_var(arena: &mut ParseArena, name: StrIdx) -> StrIdx {
    let var = format!("spice_field_{}", arena.get_string(name));
    arena.intern_string(&var)
}

fn require_codec(codec: Option<Expression>, what: &str) -> SpiceResult<Expression> {
    codec.ok_or_else(|| format!("Internal spice error: missing {what}"))
}

fn require_encoder(encoder: Option<Expression>) -> SpiceResult<Expression> {
    require_codec(encoder, "encoder")
}

fn require_decoder(decoder: Option<Expression>) -> SpiceResult<Expression> {
    require_codec(decoder, "decoder")
}

fn lident_path_static(arena: &mut ParseArena, parts: &[&str]) -> LidentIdx {
    if parts.is_empty() {
        return {
            let lident_name = arena.intern_string("");
            arena.push_lident_from_idx(lident_name)
        };
    }
    if parts.len() == 1 {
        if parts[0] == "v" {
            let idx = arena.spice_runtime_v();
            return arena.push_lident_from_idx(idx);
        }
        return {
            let lident_name = arena.intern_string(parts[0]);
            arena.push_lident_from_idx(lident_name)
        };
    }
    let first = match parts[0] {
        "JSON" => arena.spice_json_str(),
        "Option" => arena.spice_option_str(),
        "Dict" => arena.spice_dict_str(),
        "Result" => arena.spice_result_str(),
        "Array" => arena.spice_array_str(),
        _ => arena.intern_string(parts[0]),
    };
    let mut lid = Longident::Lident(first);
    for part in &parts[1..] {
        lid = Longident::Ldot(Box::new(lid), arena.intern_string(part));
    }
    arena.push_longident(lid)
}

fn lident_path_parse(arena: &mut ParseArena, parts: &[&str]) -> LidentIdx {
    if parts.is_empty() {
        return {
            let lident_name = arena.intern_string("");
            arena.push_lident_from_idx(lident_name)
        };
    }
    let mut lid = Longident::Lident(arena.push_string(parts[0]));
    for part in &parts[1..] {
        lid = Longident::Ldot(Box::new(lid), arena.push_string(part));
    }
    arena.push_longident(lid)
}

fn lident_path_from_parts(arena: &mut ParseArena, parts: &[StrIdx]) -> LidentIdx {
    if parts.is_empty() {
        return {
            let lident_name = arena.intern_string("");
            arena.push_lident_from_idx(lident_name)
        };
    }
    let mut lid = Longident::Lident(parts[0]);
    for part in &parts[1..] {
        lid = Longident::Ldot(Box::new(lid), *part);
    }
    arena.push_longident(lid)
}

fn lident_path_spice_prefix(arena: &mut ParseArena, prefix: StrIdx, suffix: &str) -> LidentIdx {
    let suffix_idx = arena.intern_string(suffix);
    lident_path_from_parts(arena, &[prefix, suffix_idx])
}

/// O(path depth) borrowed comparisons and O(1) stack; no allocation.
/// In particular, checking every field type does not build a temporary Vec.
fn longident_matches(arena: &ParseArena, lid_idx: LidentIdx, parts: &[&str]) -> bool {
    longident_matches_borrowed(arena, arena.get_longident(lid_idx), parts).0
}

/// O(path depth), inspecting each path segment at most once. The count is used
/// by the 10,000-segment cost test and discarded by production callers.
fn longident_matches_borrowed(arena: &ParseArena, mut lid: &Longident, mut parts: &[&str]) -> (bool, usize) {
    let mut steps = 0;
    loop {
        steps += 1;
        match lid {
            Longident::Lident(name) => return (parts.len() == 1 && arena.get_string(*name) == parts[0], steps),
            Longident::Ldot(prefix, name) => {
                let Some((last, rest)) = parts.split_last() else { return (false, steps); };
                if arena.get_string(*name) != *last { return (false, steps); }
                lid = prefix;
                parts = rest;
            }
            // Preserve the previous collector's behaviour: an application
            // contributes no segments, even as the prefix of a dotted path.
            Longident::Lapply(_, _) => return (parts.is_empty(), steps),
        }
    }
}

fn expr_ident_with_loc(lid_idx: LidentIdx, ident_loc: LocIdx, expr_loc: LocIdx) -> Expression {
    Expression {
        pexp_desc: ExpressionDesc::Pexp_ident(Located::new(lid_idx, ident_loc)),
        pexp_loc: expr_loc,
        pexp_attributes: Attributes::new(),
    }
}

fn expr_ident_path(arena: &mut ParseArena, parts: &[&str]) -> Expression {
    let lid_idx = lident_path_static(arena, parts);
    expr_ident_with_loc(lid_idx, arena.dummy_loc(), arena.dummy_loc())
}

fn expr_ident_spice_prefix(arena: &mut ParseArena, prefix: StrIdx, suffix: &str) -> Expression {
    let lid_idx = lident_path_spice_prefix(arena, prefix, suffix);
    expr_ident_with_loc(lid_idx, arena.dummy_loc(), arena.dummy_loc())
}

fn expr_ident_spice_codecs_with_loc(
    arena: &mut ParseArena,
    suffix: &str,
    lid_loc: LocIdx,
) -> Expression {
    let prefix = arena.spice_codecs_str();
    let lid_idx = lident_path_spice_prefix(arena, prefix, suffix);
    expr_ident_with_loc(lid_idx, lid_loc, lid_loc)
}

fn expr_ident_spice_records(arena: &mut ParseArena, suffix: &str) -> Expression {
    let prefix = arena.spice_records_str();
    expr_ident_spice_prefix(arena, prefix, suffix)
}

fn expr_ident_path_mknoloc(arena: &mut ParseArena, parts: &[&str]) -> Expression {
    let lid_idx = lident_path_static(arena, parts);
    expr_ident_with_loc(lid_idx, arena.none_loc(), arena.dummy_loc())
}

fn expr_ident_path_with_lid_loc(
    arena: &mut ParseArena,
    parts: &[&str],
    lid_loc: LocIdx,
) -> Expression {
    let lid_idx = lident_path_static(arena, parts);
    expr_ident_with_loc(lid_idx, lid_loc, lid_loc)
}

fn expr_ident_path_dynamic(
    arena: &mut ParseArena,
    parts: &[&str],
    ident_loc: LocIdx,
) -> Expression {
    let lid_idx = lident_path_parse(arena, parts);
    expr_ident_with_loc(lid_idx, ident_loc, arena.dummy_loc())
}

fn expr_ident_path_dynamic_mknoloc(arena: &mut ParseArena, parts: &[&str]) -> Expression {
    expr_ident_path_dynamic(arena, parts, arena.none_loc())
}

fn expr_ident_from_str_idx(arena: &mut ParseArena, idx: StrIdx, ident_loc: LocIdx) -> Expression {
    let lid_idx = arena.push_lident_from_idx(idx);
    expr_ident_with_loc(lid_idx, ident_loc, arena.dummy_loc())
}

fn expr_ident_dynamic(arena: &mut ParseArena, name: String) -> Expression {
    let idx = arena.push_string(name);
    expr_ident_from_str_idx(arena, idx, arena.none_loc())
}

fn expr_constant(constant: Constant, arena: &mut ParseArena) -> Expression {
    Expression {
        pexp_desc: ExpressionDesc::Pexp_constant(constant),
        pexp_loc: arena.dummy_loc(),
        pexp_attributes: Attributes::new(),
    }
}

fn expr_constant_literal(arena: &mut ParseArena, value: &str) -> Expression {
    arena.register_shareable_literal(value);
    expr_constant(arena.string_constant(value), arena)
}

fn expr_apply(
    funct: Expression,
    args: Vec<(ArgLabel, Expression)>,
    partial: bool,
    loc: LocIdx,
    arena: &mut ParseArena,
) -> Expression {
    let funct_idx = arena.push_expr(funct);
    let args_idx: Vec<(ArgLabel, ExprIdx)> = args
        .into_iter()
        .map(|(lbl, e)| (lbl, arena.push_expr(e)))
        .collect();
    Expression {
        pexp_desc: ExpressionDesc::Pexp_apply(PexpApply {
            funct: funct_idx,
            args: arena.push_apply_args(&args_idx),
            partial,
            transformed_jsx: false,
        }),
        pexp_loc: loc,
        pexp_attributes: Attributes::new(),
    }
}

fn expr_fun(
    arg_label: ArgLabel,
    lhs: Pattern,
    rhs: Expression,
    arity: Option<i32>,
    arena: &mut ParseArena,
) -> Expression {
    let arity_idx = arena.push_arity(arity);
    let rhs_idx = arena.push_expr(rhs);
    let lhs_idx = arena.push_pat(lhs);
    Expression {
        pexp_desc: ExpressionDesc::Pexp_fun(Box::new(PexpFun {
            arg_label,
            default: None,
            lhs: lhs_idx,
            rhs: rhs_idx,
            arity: arity_idx,
            is_async: false,
        })),
        pexp_loc: arena.dummy_loc(),
        pexp_attributes: Attributes::new(),
    }
}

fn expr_fun_with_loc(
    arg_label: ArgLabel,
    lhs: Pattern,
    rhs: Expression,
    arity: Option<i32>,
    loc: LocIdx,
    arena: &mut ParseArena,
) -> Expression {
    let arity_idx = arena.push_arity(arity);
    let rhs_idx = arena.push_expr(rhs);
    let lhs_idx = arena.push_pat(lhs);
    Expression {
        pexp_desc: ExpressionDesc::Pexp_fun(Box::new(PexpFun {
            arg_label,
            default: None,
            lhs: lhs_idx,
            rhs: rhs_idx,
            arity: arity_idx,
            is_async: false,
        })),
        pexp_loc: loc,
        pexp_attributes: Attributes::new(),
    }
}

fn expr_tuple(items: Vec<Expression>, arena: &mut ParseArena) -> Expression {
    let items_idx: Vec<ExprIdx> = items.into_iter().map(|e| arena.push_expr(e)).collect();
    Expression {
        pexp_desc: ExpressionDesc::Pexp_tuple(arena.push_expr_list(&items_idx)),
        pexp_loc: arena.dummy_loc(),
        pexp_attributes: Attributes::new(),
    }
}

fn expr_array(items: Vec<Expression>, arena: &mut ParseArena) -> Expression {
    let items_idx: Vec<ExprIdx> = items.into_iter().map(|e| arena.push_expr(e)).collect();
    Expression {
        pexp_desc: ExpressionDesc::Pexp_array(arena.push_expr_list(&items_idx)),
        pexp_loc: arena.dummy_loc(),
        pexp_attributes: Attributes::new(),
    }
}

/// The constructor argument list the upstream PPX bridge
/// (`Ast_mapper_from0.decode_args`) builds from this PPX's single v0
/// payload: a tuple splits into arguments only for `::`; anything else is
/// the one argument. The list is located at the payload, or at the node
/// when there is none.
fn bridge_expr_args(
    split_tuple: bool,
    arg: Option<Expression>,
    node_loc: LocIdx,
    arena: &mut ParseArena,
) -> Located<crate::parse_arena::ExprList> {
    match arg {
        None => Located::new(crate::parse_arena::ExprList::EMPTY, node_loc),
        Some(arg) => {
            let loc = arg.pexp_loc;
            match arg.pexp_desc {
                ExpressionDesc::Pexp_tuple(items)
                    if split_tuple && arg.pexp_attributes.is_empty() =>
                {
                    Located::new(items, loc)
                }
                _ => {
                    let arg = arena.push_expr(arg);
                    arena.expr_ctor_args(&[arg], loc)
                }
            }
        }
    }
}

/// `bridge_expr_args` for patterns.
fn bridge_pat_args(
    split_tuple: bool,
    arg: Option<Pattern>,
    node_loc: LocIdx,
    arena: &mut ParseArena,
) -> Located<crate::parse_arena::PatList> {
    match arg {
        None => Located::new(crate::parse_arena::PatList::EMPTY, node_loc),
        Some(arg) => {
            let loc = arg.ppat_loc;
            match arg.ppat_desc {
                PatternDesc::Ppat_tuple(items) if split_tuple && arg.ppat_attributes.is_empty() => {
                    Located::new(items, loc)
                }
                _ => {
                    let arg = arena.push_pat(arg);
                    arena.pat_ctor_args(&[arg], loc)
                }
            }
        }
    }
}

fn expr_construct(
    lid_idx: LidentIdx,
    arg: Option<Expression>,
    arena: &mut ParseArena,
) -> Expression {
    expr_construct_with_loc(lid_idx, arg, arena.none_loc(), arena)
}

fn expr_construct_with_loc(
    lid_idx: LidentIdx,
    arg: Option<Expression>,
    lid_loc: LocIdx,
    arena: &mut ParseArena,
) -> Expression {
    let expr_loc = arena.dummy_loc();
    expr_construct_with_locs(lid_idx, arg, lid_loc, expr_loc, arena)
}

fn expr_construct_with_locs(
    lid_idx: LidentIdx,
    arg: Option<Expression>,
    lid_loc: LocIdx,
    expr_loc: LocIdx,
    arena: &mut ParseArena,
) -> Expression {
    let split_tuple = arena.is_lident(lid_idx, "::");
    let args = bridge_expr_args(split_tuple, arg, expr_loc, arena);
    Expression {
        pexp_desc: ExpressionDesc::Pexp_construct(Located::new(lid_idx, lid_loc), args),
        pexp_loc: expr_loc,
        pexp_attributes: Attributes::new(),
    }
}

fn expr_variant(
    label: Cow<'static, str>,
    arg: Option<Expression>,
    arena: &mut ParseArena,
) -> Expression {
    let loc = arena.dummy_loc();
    let args = bridge_expr_args(false, arg, loc, arena);
    Expression {
        pexp_desc: ExpressionDesc::Pexp_variant(Box::new((label, args))),
        pexp_loc: loc,
        pexp_attributes: Attributes::new(),
    }
}

fn expr_match(expr: Expression, cases: Vec<Case>, arena: &mut ParseArena) -> Expression {
    let expr_idx = arena.push_expr(expr);
    Expression {
        pexp_desc: ExpressionDesc::Pexp_match((expr_idx, arena.push_case_list(&cases))),
        pexp_loc: arena.dummy_loc(),
        pexp_attributes: Attributes::new(),
    }
}

fn expr_ifthenelse(
    cond: Expression,
    then_expr: Expression,
    else_expr: Option<Expression>,
    arena: &mut ParseArena,
) -> Expression {
    let cond_idx = arena.push_expr(cond);
    let then_idx = arena.push_expr(then_expr);
    let else_idx = else_expr.map(|e| arena.push_expr(e));
    Expression {
        pexp_desc: ExpressionDesc::Pexp_ifthenelse(Box::new((cond_idx, then_idx, else_idx))),
        pexp_loc: arena.dummy_loc(),
        pexp_attributes: Attributes::new(),
    }
}

fn expr_let(
    rec_flag: RecFlag,
    bindings: Vec<ValueBinding>,
    body: Expression,
    arena: &mut ParseArena,
) -> Expression {
    let body_idx = arena.push_expr(body);
    Expression {
        pexp_desc: ExpressionDesc::Pexp_let((rec_flag, arena.push_vb_list(&bindings), body_idx)),
        pexp_loc: arena.dummy_loc(),
        pexp_attributes: Attributes::new(),
    }
}

fn expr_constraint(expr: Expression, typ: CoreType, arena: &mut ParseArena) -> Expression {
    let expr_idx = arena.push_expr(expr);
    let typ_idx = arena.push_core_type(typ);
    Expression {
        pexp_desc: ExpressionDesc::Pexp_constraint(Box::new((expr_idx, typ_idx))),
        pexp_loc: arena.dummy_loc(),
        pexp_attributes: Attributes::new(),
    }
}

fn expr_field_with_loc(
    expr: Expression,
    lid_idx: LidentIdx,
    lid_loc: LocIdx,
    arena: &mut ParseArena,
) -> Expression {
    let expr_idx = arena.push_expr(expr);
    Expression {
        pexp_desc: ExpressionDesc::Pexp_field(expr_idx, Located::new(lid_idx, lid_loc)),
        pexp_loc: arena.dummy_loc(),
        pexp_attributes: Attributes::new(),
    }
}

fn expr_field(expr: Expression, lid_idx: LidentIdx, arena: &mut ParseArena) -> Expression {
    expr_field_with_loc(expr, lid_idx, arena.none_loc(), arena)
}

fn expr_record(
    fields: Vec<ExpressionRecordField>,
    base: Option<Expression>,
    arena: &mut ParseArena,
) -> Expression {
    let base_idx = base.map(|b| arena.push_expr(b));
    Expression {
        pexp_desc: ExpressionDesc::Pexp_record((arena.push_expr_field_list(&fields), base_idx)),
        pexp_loc: arena.dummy_loc(),
        pexp_attributes: Attributes::new(),
    }
}

fn pat_any(arena: &mut ParseArena) -> Pattern {
    Pattern {
        ppat_desc: PatternDesc::Ppat_any,
        ppat_loc: arena.dummy_loc(),
        ppat_attributes: Attributes::new(),
    }
}

fn pat_var_idx(arena: &mut ParseArena, idx: StrIdx, loc: LocIdx) -> Pattern {
    Pattern {
        ppat_desc: PatternDesc::Ppat_var(Located::new(idx, loc)),
        ppat_loc: arena.dummy_loc(),
        ppat_attributes: Attributes::new(),
    }
}

fn pat_var_idx_with_loc(_arena: &mut ParseArena, idx: StrIdx, loc: LocIdx) -> Pattern {
    Pattern {
        ppat_desc: PatternDesc::Ppat_var(Located::new(idx, loc)),
        ppat_loc: loc,
        ppat_attributes: Attributes::new(),
    }
}

fn pat_var(arena: &mut ParseArena, name: &str, loc: LocIdx) -> Pattern {
    let idx = if name == "v" {
        arena.spice_pat_v()
    } else {
        arena.intern_string(name)
    };
    pat_var_idx(arena, idx, loc)
}

fn pat_var_with_loc(arena: &mut ParseArena, name: &str, loc: LocIdx) -> Pattern {
    let idx = if name == "v" {
        arena.spice_pat_v()
    } else {
        arena.intern_string(name)
    };
    pat_var_idx_with_loc(arena, idx, loc)
}

fn pat_var_dynamic(arena: &mut ParseArena, name: &str, loc: LocIdx) -> Pattern {
    let idx = arena.push_string(name);
    pat_var_idx(arena, idx, loc)
}

fn pat_var_none(arena: &mut ParseArena, name: &str) -> Pattern {
    pat_var(arena, name, arena.none_loc())
}

fn pat_var_dummy(arena: &mut ParseArena, name: &str) -> Pattern {
    pat_var(arena, name, arena.dummy_loc())
}

fn pat_tuple(items: Vec<Pattern>, arena: &mut ParseArena) -> Pattern {
    let items_idx: Vec<PatIdx> = items.into_iter().map(|p| arena.push_pat(p)).collect();
    Pattern {
        ppat_desc: PatternDesc::Ppat_tuple(arena.push_pat_list(&items_idx)),
        ppat_loc: arena.dummy_loc(),
        ppat_attributes: Attributes::new(),
    }
}

fn pat_array(items: Vec<Pattern>, arena: &mut ParseArena) -> Pattern {
    let items_idx: Vec<PatIdx> = items.into_iter().map(|p| arena.push_pat(p)).collect();
    Pattern {
        ppat_desc: PatternDesc::Ppat_array(arena.push_pat_list(&items_idx)),
        ppat_loc: arena.dummy_loc(),
        ppat_attributes: Attributes::new(),
    }
}

fn pat_construct(lid_idx: LidentIdx, arg: Option<Pattern>, arena: &mut ParseArena) -> Pattern {
    let loc = arena.none_loc();
    pat_construct_with_loc(lid_idx, arg, loc, arena)
}

fn pat_construct_with_loc(
    lid_idx: LidentIdx,
    arg: Option<Pattern>,
    loc: LocIdx,
    arena: &mut ParseArena,
) -> Pattern {
    let pat_loc = arena.dummy_loc();
    let split_tuple = arena.is_lident(lid_idx, "::");
    let args = bridge_pat_args(split_tuple, arg, pat_loc, arena);
    Pattern {
        ppat_desc: PatternDesc::Ppat_construct(Located::new(lid_idx, loc), args),
        ppat_loc: pat_loc,
        ppat_attributes: Attributes::new(),
    }
}

fn pat_variant(label: Cow<'static, str>, arg: Option<Pattern>, arena: &mut ParseArena) -> Pattern {
    let loc = arena.dummy_loc();
    let args = bridge_pat_args(false, arg, loc, arena);
    Pattern {
        ppat_desc: PatternDesc::Ppat_variant(Box::new((label, args))),
        ppat_loc: loc,
        ppat_attributes: Attributes::new(),
    }
}

fn pat_constraint(pat: Pattern, typ: CoreType, arena: &mut ParseArena) -> Pattern {
    let pat_idx = arena.push_pat(pat);
    let typ_idx = arena.push_core_type(typ);
    Pattern {
        ppat_desc: PatternDesc::Ppat_constraint(Box::new((pat_idx, typ_idx))),
        ppat_loc: arena.dummy_loc(),
        ppat_attributes: Attributes::new(),
    }
}

fn case(pat: Pattern, rhs: Expression, arena: &mut ParseArena) -> Case {
    let pat_idx = arena.push_pat(pat);
    let rhs_idx = arena.push_expr(rhs);
    Case {
        pc_bar: None,
        pc_lhs: pat_idx,
        pc_guard: None,
        pc_rhs: rhs_idx,
    }
}

fn tuple_expr_or_singleton(items: Vec<Expression>, arena: &mut ParseArena) -> Expression {
    if items.len() == 1 {
        items.into_iter().next().unwrap()
    } else {
        expr_tuple(items, arena)
    }
}

fn tuple_pat_or_singleton(items: Vec<Pattern>, arena: &mut ParseArena) -> Pattern {
    if items.len() == 1 {
        items.into_iter().next().unwrap()
    } else {
        pat_tuple(items, arena)
    }
}

fn mk_type_constr_with_lid_loc(
    lid_idx: LidentIdx,
    lid_loc: LocIdx,
    args: Vec<CoreType>,
    arena: &mut ParseArena,
) -> CoreType {
    let args_idx: Vec<CoreTypeIdx> = args
        .into_iter()
        .map(|ct| arena.push_core_type(ct))
        .collect();
    CoreType {
        ptyp_desc: CoreTypeDesc::Ptyp_constr((
            Located::new(lid_idx, lid_loc),
            arena.push_type_list(&args_idx),
        )),
        ptyp_loc: arena.dummy_loc(),
        ptyp_attributes: Attributes::new(),
    }
}

fn mk_type_constr(lid_idx: LidentIdx, args: Vec<CoreType>, arena: &mut ParseArena) -> CoreType {
    mk_type_constr_with_lid_loc(lid_idx, arena.none_loc(), args, arena)
}

fn mk_type_var(name: &str, arena: &mut ParseArena) -> CoreType {
    CoreType {
        ptyp_desc: CoreTypeDesc::Ptyp_var(arena.intern(name)),
        ptyp_loc: arena.dummy_loc(),
        ptyp_attributes: Attributes::new(),
    }
}

fn mk_type_arrow(arg_type: CoreType, ret_type: CoreType, arena: &mut ParseArena) -> CoreType {
    mk_type_arrow_with_arity(arg_type, ret_type, Some(1), arena)
}

fn mk_type_arrow_with_arity(
    arg_type: CoreType,
    ret_type: CoreType,
    arity: Option<i32>,
    arena: &mut ParseArena,
) -> CoreType {
    let arg_type_idx = arena.push_core_type(arg_type);
    let arg = TypeArg {
        fixed: None,
        attrs: Attributes::new(),
        lbl: ArgLabel::Nolabel,
        typ: arg_type_idx,
    };
    let ret_idx = arena.push_core_type(ret_type);
    CoreType {
        ptyp_desc: CoreTypeDesc::Ptyp_arrow(Box::new((
            Box::new(arg),
            ret_idx,
            arena.push_arity(arity),
        ))),
        ptyp_loc: arena.dummy_loc(),
        ptyp_attributes: Attributes::new(),
    }
}

fn ctyp_json_t(arena: &mut ParseArena) -> CoreType {
    let json_idx = arena.spice_json_str();
    let t_idx = arena.spice_json_t_str();
    let json_lid = lident_path_from_parts(arena, &[json_idx, t_idx]);
    mk_type_constr_with_lid_loc(json_lid, arena.dummy_loc(), vec![], arena)
}

fn ctyp_json_t_const(arena: &mut ParseArena) -> CoreType {
    let json_lid = arena.spice_json_ctyp_lident();
    mk_type_constr(json_lid, vec![], arena)
}

fn make_ident_expr(arena: &mut ParseArena, name: &str) -> Expression {
    let lid_idx = lident_path_parse(arena, &[name]);
    expr_ident_with_loc(lid_idx, arena.dummy_loc(), arena.dummy_loc())
}

fn get_attribute_by_name<'a>(
    attrs: &'a [Attribute],
    name: &str,
    arena: &ParseArena,
) -> Result<Option<&'a Attribute>, String> {
    let mut found: Option<&Attribute> = None;
    for attr in attrs {
        let attr_name = arena.get_string(attr.0.txt);
        if attr_name == name {
            if found.is_some() {
                return Err(format!("Too many occurrences of \"{}\" attribute", name));
            }
            found = Some(attr);
        }
    }
    Ok(found)
}

/// utils.ml `get_generator_settings_from_attributes`.
fn get_generator_settings_from_attributes(
    attrs: &[Attribute],
    arena: &mut ParseArena,
) -> Result<Option<GeneratorSettings>, String> {
    let serde = serde::get_serde_from_attributes(attrs, arena)?;
    let make = |do_encode, do_decode| {
        Ok(Some(GeneratorSettings {
            do_encode,
            do_decode,
            serde,
        }))
    };
    match get_attribute_by_name(attrs, ANNOTATION_NAME, arena)? {
        Some(_) => make(true, true),
        None => {
            let decode = get_attribute_by_name(attrs, "spice.decode", arena)?;
            let encode = get_attribute_by_name(attrs, "spice.encode", arena)?;
            match (decode, encode) {
                (Some(_), Some(_)) => make(true, true),
                (Some(_), None) => make(false, true),
                (None, Some(_)) => make(true, false),
                (None, None) if serde.is_some() => make(true, true),
                (None, None) => Ok(None),
            }
        }
    }
}

fn get_expression_from_payload(attr: &Attribute, arena: &ParseArena) -> Result<Expression, String> {
    let payload = &attr.1;
    match payload {
        Payload::PStr(items) => {
            if items.len() != 1 {
                return Err("Expected expression as attribute payload".to_string());
            }
            match &items[0].pstr_desc {
                StructureItemDesc::Pstr_eval(inner) => {
                    let (ref expr_idx, _) = **inner;
                    Ok(arena.get_expr(*expr_idx).clone())
                }
                _ => Err("Expected expression as attribute payload".to_string()),
            }
        }
        _ => Err("Expected expression as attribute payload".to_string()),
    }
}

fn get_param_names(
    params: &[(CoreTypeIdx, crate::parser::ast::Variance)],
    arena: &ParseArena,
) -> Result<Vec<String>, String> {
    let mut names = Vec::with_capacity(params.len());
    for (typ_idx, _) in params {
        let typ = arena.get_core_type(*typ_idx);
        match &typ.ptyp_desc {
            CoreTypeDesc::Ptyp_var(name) => names.push(arena.get_string(*name).to_string()),
            _ => return Err("Unhandled param type".to_string()),
        }
    }
    Ok(names)
}

/// The constant a `@spice.as` payload denotes. The external PPX reads the
/// Parsetree0 form, where a backquoted string without interpolations is a
/// `Pconst_string (source, Some "js")` constant (ast_mapper_to0.ml
/// `Pexp_template`), which `ast_mapper_from0.ml` `map_constant` reads back as
/// a string constant.
fn alias_constant(expr: &Expression, arena: &mut ParseArena) -> Option<Constant> {
    match &expr.pexp_desc {
        ExpressionDesc::Pexp_constant(constant) => Some(*constant),
        ExpressionDesc::Pexp_template(template)
            if template.values.is_empty() && template.source_segments.len() == 1 =>
        {
            let source = arena.get_string(template.source_segments[0].txt);
            let literal = crate::string_literal::string_from_source(source)?;
            Some(Constant::String(arena.push_string_literal(&literal)))
        }
        _ => None,
    }
}

/// The semantic value of `alias_constant expr` when it is a string.
pub(super) fn alias_string_semantic(expr: &Expression, arena: &ParseArena) -> Option<String> {
    match &expr.pexp_desc {
        ExpressionDesc::Pexp_constant(Constant::String(literal)) => {
            Some(literal.semantic(arena).to_string())
        }
        ExpressionDesc::Pexp_template(template)
            if template.values.is_empty() && template.source_segments.len() == 1 =>
        {
            let source = arena.get_string(template.source_segments[0].txt);
            crate::string_literal::string_from_source(source)
                .map(|literal| literal.semantic().to_string())
        }
        _ => None,
    }
}

fn get_string_from_expression(
    expr: &Expression,
    arena: &mut ParseArena,
) -> Result<Option<Constant>, String> {
    match alias_constant(expr, arena) {
        Some(constant @ Constant::String(_)) => Ok(Some(constant)),
        Some(Constant::Float(_, _)) => Ok(None),
        _ => Err("cannot find a name??".to_string()),
    }
}

fn get_float_from_expression(
    expr: &Expression,
    arena: &mut ParseArena,
) -> Result<Option<Constant>, String> {
    match alias_constant(expr, arena) {
        Some(Constant::String(_)) => Ok(None),
        Some(constant @ Constant::Float(_, _)) => Ok(Some(constant)),
        _ => Err("cannot find a name??".to_string()),
    }
}

fn index_const(i: usize, arena: &mut ParseArena) -> Expression {
    let value = format!("[{}]", i);
    expr_constant(arena.string_constant(&value), arena)
}

fn check_option_type(typ_idx: &CoreTypeIdx, arena: &ParseArena) -> bool {
    let typ = arena.get_core_type(*typ_idx);
    match &typ.ptyp_desc {
        CoreTypeDesc::Ptyp_constr(inner) => {
            let (ref lid, ref args) = *inner;
            longident_matches(arena, lid.txt, &["option"]) && args.len() == 1
        }
        _ => false,
    }
}

fn expr_spice_error_with_prefix(
    arena: &mut ParseArena,
    prefix: StrIdx,
    message: Expression,
    value: Expression,
    path: Option<Expression>,
) -> Expression {
    let func = expr_ident_spice_prefix(arena, prefix, "error");
    let mut args: Vec<(ArgLabel, Expression)> = Vec::new();
    if let Some(path_expr) = path {
        arena.register_shareable_literal("path");
        let label_idx = arena.intern_string("path");
        args.push((
            ArgLabel::Labelled(Located::new(label_idx, arena.none_loc())),
            path_expr,
        ));
    }
    args.push((ArgLabel::Nolabel, message));
    args.push((ArgLabel::Nolabel, value));
    expr_apply(func, args, false, arena.dummy_loc(), arena)
}

fn expr_spice_error_records(
    arena: &mut ParseArena,
    message: Expression,
    value: Expression,
    path: Option<Expression>,
) -> Expression {
    let prefix = arena.spice_records_str();
    expr_spice_error_with_prefix(arena, prefix, message, value, path)
}

fn expr_spice_error_variants(
    arena: &mut ParseArena,
    message: Expression,
    value: Expression,
    path: Option<Expression>,
) -> Expression {
    let prefix = arena.spice_variants_str();
    expr_spice_error_with_prefix(arena, prefix, message, value, path)
}

fn expr_spice_error_polyvars(
    arena: &mut ParseArena,
    message: Expression,
    value: Expression,
    path: Option<Expression>,
) -> Expression {
    let prefix = arena.spice_polyvars_str();
    expr_spice_error_with_prefix(arena, prefix, message, value, path)
}

fn expr_spice_error_tuple(
    arena: &mut ParseArena,
    message: Expression,
    value: Expression,
    path: Option<Expression>,
) -> Expression {
    let prefix = arena.spice_tuple_str();
    expr_spice_error_with_prefix(arena, prefix, message, value, path)
}

fn expr_concat(arena: &mut ParseArena, left: Expression, right: Expression) -> Expression {
    let op = expr_ident_path(arena, &["++"]);
    expr_apply(
        op,
        vec![(ArgLabel::Nolabel, left), (ArgLabel::Nolabel, right)],
        false,
        arena.dummy_loc(),
        arena,
    )
}

fn expr_equal(arena: &mut ParseArena, left: Expression, right: Expression) -> Expression {
    let lid_idx = lident_path_static(arena, &["=="]);
    let op = expr_ident_with_loc(lid_idx, arena.none_loc(), arena.dummy_loc());
    expr_apply(
        op,
        vec![(ArgLabel::Nolabel, left), (ArgLabel::Nolabel, right)],
        false,
        arena.dummy_loc(),
        arena,
    )
}

fn expr_not_equal(arena: &mut ParseArena, left: Expression, right: Expression) -> Expression {
    let lid_idx = lident_path_static(arena, &["!="]);
    let op = expr_ident_with_loc(lid_idx, arena.dummy_loc(), arena.dummy_loc());
    expr_apply(
        op,
        vec![(ArgLabel::Nolabel, left), (ArgLabel::Nolabel, right)],
        false,
        arena.dummy_loc(),
        arena,
    )
}

fn expr_not_equal_strict(
    arena: &mut ParseArena,
    left: Expression,
    right: Expression,
) -> Expression {
    let lid_idx = lident_path_static(arena, &["!=="]);
    let op = expr_ident_with_loc(lid_idx, arena.dummy_loc(), arena.dummy_loc());
    expr_apply(
        op,
        vec![(ArgLabel::Nolabel, left), (ArgLabel::Nolabel, right)],
        false,
        arena.dummy_loc(),
        arena,
    )
}

fn build_ifthenelse_with_prefix(
    arena: &mut ParseArena,
    cases: Vec<(Expression, Expression)>,
    prefix: StrIdx,
) -> Expression {
    let iter = cases.into_iter().rev();
    let v_expr = expr_ident_path(arena, &["v"]);
    let not_matched = expr_constant_literal(arena, "Not matched");
    let mut acc = expr_spice_error_with_prefix(arena, prefix, not_matched, v_expr, None);
    for (if_expr, then_expr) in iter {
        acc = expr_ifthenelse(if_expr, then_expr, Some(acc), arena);
    }
    acc
}

fn tuple_or_singleton_expr(items: Vec<Expression>, arena: &mut ParseArena) -> Expression {
    tuple_expr_or_singleton(items, arena)
}

fn tuple_or_singleton_pat(items: Vec<Pattern>, arena: &mut ParseArena) -> Pattern {
    tuple_pat_or_singleton(items, arena)
}

fn generate_error_case(
    num_args: usize,
    index: usize,
    has_type_offset: bool,
    arena: &mut ParseArena,
) -> Case {
    let mut pats = Vec::with_capacity(num_args);
    for which in 0..num_args {
        if which == index {
            let e_loc = arena.dummy_loc();
            let e_pat = pat_var(arena, "e", e_loc);
            let decode_error_type = mk_type_constr_with_lid_loc(
                lident_path_parse(arena, &["Spice", "decodeError"]),
                arena.dummy_loc(),
                vec![],
                arena,
            );
            let err_pat = pat_constraint(e_pat, decode_error_type, arena);
            let error_lid = {
                let lident_name = arena.intern_string("Error");
                arena.push_lident_from_idx(lident_name)
            };
            pats.push(pat_construct_with_loc(
                error_lid,
                Some(err_pat),
                arena.dummy_loc(),
                arena,
            ));
        } else {
            pats.push(pat_any(arena));
        }
    }
    let lhs = tuple_or_singleton_pat(pats, arena);

    let e_expr = expr_ident_path(arena, &["e"]);
    let path_field = expr_field_with_loc(
        e_expr.clone(),
        {
            let lident_name = arena.intern_string("path");
            arena.push_lident_from_idx(lident_name)
        },
        arena.dummy_loc(),
        arena,
    );
    let index_expr = index_const(index + usize::from(has_type_offset), arena);
    let new_path = expr_concat(arena, index_expr, path_field);

    let record_field = ExpressionRecordField {
        lid: Located::new(
            {
                let lident_name = arena.intern_string("path");
                arena.push_lident_from_idx(lident_name)
            },
            arena.dummy_loc(),
        ),
        expr: arena.push_expr(new_path),
        opt: false,
    };
    let record_expr = expr_record(vec![record_field], Some(e_expr), arena);
    let error_expr = expr_construct_with_loc(
        {
            let lident_name = arena.intern_string("Error");
            arena.push_lident_from_idx(lident_name)
        },
        Some(record_expr),
        arena.dummy_loc(),
        arena,
    );

    let lhs_idx = arena.push_pat(lhs);
    let rhs_idx = arena.push_expr(error_expr);
    Case {
        pc_bar: None,
        pc_lhs: lhs_idx,
        pc_guard: None,
        pc_rhs: rhs_idx,
    }
}

fn tuple_generate_encoder(
    composite_encoders: Vec<Expression>,
    arena: &mut ParseArena,
) -> Expression {
    let mut arr_items = Vec::with_capacity(composite_encoders.len());
    for (i, encoder) in composite_encoders.iter().enumerate() {
        let v_expr = expr_ident_dynamic(arena, format!("v{}", i));
        let applied = expr_apply(
            encoder.clone(),
            vec![(ArgLabel::Nolabel, v_expr)],
            false,
            arena.dummy_loc(),
            arena,
        );
        arr_items.push(applied);
    }

    let arr_expr = expr_array(arr_items, arena);
    let json_array = expr_construct_with_loc(
        lident_path_static(arena, &["JSON", "Array"]),
        Some(arr_expr),
        arena.dummy_loc(),
        arena,
    );
    let json_t = ctyp_json_t_const(arena);
    let constrained = expr_constraint(json_array, json_t, arena);

    let mut pat_vars = Vec::with_capacity(composite_encoders.len());
    for i in 0..composite_encoders.len() {
        let v_loc = arena.none_loc();
        pat_vars.push(pat_var_dynamic(arena, &format!("v{}", i), v_loc));
    }
    let deconstructor = pat_tuple(pat_vars, arena);

    expr_fun(
        ArgLabel::Nolabel,
        deconstructor,
        constrained,
        Some(1),
        arena,
    )
}

fn tuple_generate_decode_success_case(num_args: usize, arena: &mut ParseArena) -> Case {
    let mut pats = Vec::with_capacity(num_args);
    for i in 0..num_args {
        let v_loc = arena.none_loc();
        let v_pat = pat_var_dynamic(arena, &format!("v{}", i), v_loc);
        let ok_lid = {
            let lident_name = arena.intern_string("Ok");
            arena.push_lident_from_idx(lident_name)
        };
        pats.push(pat_construct_with_loc(
            ok_lid,
            Some(v_pat),
            arena.dummy_loc(),
            arena,
        ));
    }
    let lhs = tuple_or_singleton_pat(pats, arena);

    let mut exprs = Vec::with_capacity(num_args);
    for i in 0..num_args {
        exprs.push(expr_ident_dynamic(arena, format!("v{}", i)));
    }
    let tuple = tuple_or_singleton_expr(exprs, arena);
    let ok_expr = expr_construct_with_loc(
        {
            let lident_name = arena.intern_string("Ok");
            arena.push_lident_from_idx(lident_name)
        },
        Some(tuple),
        arena.dummy_loc(),
        arena,
    );

    case(lhs, ok_expr, arena)
}

fn tuple_generate_decode_switch(
    composite_decoders: Vec<Expression>,
    arena: &mut ParseArena,
) -> Expression {
    let num_args = composite_decoders.len();
    let mut decode_exprs = Vec::with_capacity(num_args);
    for (i, decoder) in composite_decoders.iter().enumerate() {
        let v_expr = expr_ident_dynamic(arena, format!("v{}", i));
        let applied = expr_apply(
            decoder.clone(),
            vec![(ArgLabel::Nolabel, v_expr)],
            false,
            arena.dummy_loc(),
            arena,
        );
        decode_exprs.push(applied);
    }
    let tuple_expr = tuple_or_singleton_expr(decode_exprs, arena);

    let mut cases = Vec::new();
    cases.push(tuple_generate_decode_success_case(num_args, arena));
    for i in 0..num_args {
        cases.push(generate_error_case(num_args, i, false, arena));
    }

    expr_match(tuple_expr, cases, arena)
}

fn tuple_generate_decoder(
    composite_decoders: Vec<Expression>,
    arena: &mut ParseArena,
) -> Expression {
    let mut match_arr_vars = Vec::with_capacity(composite_decoders.len());
    for i in 0..composite_decoders.len() {
        let v_loc = arena.none_loc();
        match_arr_vars.push(pat_var_dynamic(arena, &format!("v{}", i), v_loc));
    }
    let array_pat = pat_array(match_arr_vars, arena);

    let json_array_pat = pat_construct_with_loc(
        lident_path_static(arena, &["JSON", "Array"]),
        Some(array_pat),
        arena.dummy_loc(),
        arena,
    );
    let json_array_any = pat_construct_with_loc(
        lident_path_static(arena, &["JSON", "Array"]),
        Some(pat_any(arena)),
        arena.dummy_loc(),
        arena,
    );

    let json_expr = expr_ident_path(arena, &["json"]);
    let constrained = expr_constraint(json_expr.clone(), ctyp_json_t_const(arena), arena);

    let mut cases = Vec::new();
    cases.push(case(
        json_array_pat,
        tuple_generate_decode_switch(composite_decoders, arena),
        arena,
    ));
    let incorrect_msg = expr_constant_literal(arena, "Incorrect cardinality");
    cases.push(case(
        json_array_any,
        expr_spice_error_tuple(arena, incorrect_msg, json_expr.clone(), None),
        arena,
    ));
    let not_tuple_msg = expr_constant_literal(arena, "Not a tuple");
    cases.push(case(
        pat_any(arena),
        expr_spice_error_tuple(arena, not_tuple_msg, json_expr, None),
        arena,
    ));

    let match_expr = expr_match(constrained, cases, arena);
    let json_loc = arena.dummy_loc();
    let fun_pat = pat_var(arena, "json", json_loc);
    expr_fun(ArgLabel::Nolabel, fun_pat, match_expr, Some(1), arena)
}

/// Which of the two codecs of a type is meant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    Encode,
    Decode,
}

/// The library function that is the codec of a built-in type constructor,
/// or `None` for `JSON.t` and for a type with its own derived codecs.
/// Cost: O(path depth) borrowed comparisons per candidate name; no allocation.
fn library_codec(
    context: EncodeContext,
    side: Side,
    lid_idx: LidentIdx,
    arena: &ParseArena,
) -> Option<&'static str> {
    let is = |parts: &[&str]| longident_matches(arena, lid_idx, parts);
    let pick = |encode: &'static str, decode: &'static str| match side {
        Side::Encode => encode,
        Side::Decode => decode,
    };
    Some(if is(&["string"]) {
        pick("stringToJson", "stringFromJson")
    } else if is(&["int"]) {
        pick("intToJson", "intFromJson")
    } else if is(&["bigint"]) {
        pick("bigintToJson", "bigintFromJson")
    } else if is(&["float"]) {
        pick("floatToJson", "floatFromJson")
    } else if is(&["bool"]) {
        pick("boolToJson", "boolFromJson")
    } else if is(&["unit"]) {
        pick("unitToJson", "unitFromJson")
    } else if is(&["array"]) {
        pick("arrayToJson", "arrayFromJson")
    } else if is(&["list"]) {
        pick("listToJson", "listFromJson")
    } else if is(&["option"]) {
        let encode = match context {
            EncodeContext::Optional => "optionToJson",
            EncodeContext::Value => "optionToNullableJson",
        };
        pick(encode, "optionFromJson")
    } else if is(&["Js", "null"]) || is(&["Js", "Null", "t"]) || is(&["Null", "t"]) {
        pick("nullToJson", "nullFromJson")
    } else if is(&["result"]) || is(&["Result", "t"]) || is(&["Belt", "Result", "t"]) {
        pick("resultToJson", "resultFromJson")
    } else if is_dict_identifier(lid_idx, arena) {
        pick("dictToJson", "dictFromJson")
    } else {
        return None;
    })
}

/// Whether the constructor is the JSON type itself, whose codec is the
/// identity. Cost: O(path depth) borrowed comparisons; no allocation.
pub(super) fn is_json_identifier(lid_idx: LidentIdx, arena: &ParseArena) -> bool {
    longident_matches(arena, lid_idx, &["Js", "Json", "t"])
        || longident_matches(arena, lid_idx, &["JSON", "t"])
}

/// The name of the derived codec of a user type: `t` gives `t_encode`,
/// `t_encodeJson` or `t_decode`, `M.t` the same in `M`. A functor
/// application has none.
/// Cost: one string of the name's length and one longident.
fn user_codec_lid(
    context: EncodeContext,
    side: Side,
    lid_idx: LidentIdx,
    arena: &mut ParseArena,
) -> Option<LidentIdx> {
    let suffix = match (side, context) {
        (Side::Encode, EncodeContext::Optional) => ENCODER_FUNC_SUFFIX,
        (Side::Encode, EncodeContext::Value) => VALUE_ENCODER_FUNC_SUFFIX,
        (Side::Decode, _) => DECODER_FUNC_SUFFIX,
    };
    match arena.get_longident(lid_idx).clone() {
        Longident::Lident(name) => {
            let new_name = format!("{}{}", arena.get_string(name), suffix);
            let idx = arena.push_string(new_name);
            Some(arena.push_lident_from_idx(idx))
        }
        Longident::Ldot(prefix, right) => {
            let new_name = format!("{}{}", arena.get_string(right), suffix);
            let new_idx = arena.push_string(new_name);
            Some(arena.push_longident(Longident::Ldot(prefix, new_idx)))
        }
        Longident::Lapply(_, _) => None,
    }
}

/// codecs.ml `generate_constr_codecs`, one side.
fn codecs_generate_constr_codec(
    context: EncodeContext,
    side: Side,
    lid: &Located<LidentIdx>,
    arena: &mut ParseArena,
) -> Option<Expression> {
    let lid_loc = lid.loc;
    if let Some(name) = library_codec(context, side, lid.txt, arena) {
        return Some(expr_ident_spice_codecs_with_loc(arena, name, lid_loc));
    }
    if is_json_identifier(lid.txt, arena) {
        let v_loc = lid_loc;
        let v_pat = pat_var_with_loc(arena, "v", v_loc);
        let v_expr = expr_ident_path_with_lid_loc(arena, &["v"], v_loc);
        let body = match side {
            Side::Encode => v_expr,
            Side::Decode => expr_construct_with_locs(
                {
                    let lident_name = arena.intern_string("Ok");
                    arena.push_lident_from_idx(lident_name)
                },
                Some(v_expr),
                v_loc,
                v_loc,
                arena,
            ),
        };
        return Some(expr_fun_with_loc(
            ArgLabel::Nolabel,
            v_pat,
            body,
            Some(1),
            v_loc,
            arena,
        ));
    }
    let lid_idx = user_codec_lid(context, side, lid.txt, arena)?;
    Some(expr_ident_with_loc(
        lid_idx,
        arena.none_loc(),
        arena.dummy_loc(),
    ))
}

fn codecs_generate_constr_codecs(
    context: EncodeContext,
    settings: GeneratorSettings,
    lid: &Located<LidentIdx>,
    arena: &mut ParseArena,
) -> (Option<Expression>, Option<Expression>) {
    let encode = if settings.do_encode {
        codecs_generate_constr_codec(context, Side::Encode, lid, arena)
    } else {
        None
    };
    let decode = if settings.do_decode {
        codecs_generate_constr_codec(context, Side::Decode, lid, arena)
    } else {
        None
    };
    (encode, decode)
}

/// codecs.ml `is_dict_identifier`.
fn is_dict_identifier(lid_idx: LidentIdx, arena: &ParseArena) -> bool {
    longident_matches(arena, lid_idx, &["dict"])
        || longident_matches(arena, lid_idx, &["Js", "Dict", "t"])
        || longident_matches(arena, lid_idx, &["Dict", "t"])
}

/// codecs.ml `generate_dict_codecs`: a dict of options leaves out the
/// entries that are `None`.
fn codecs_generate_dict_codecs(
    settings: GeneratorSettings,
    value_type: &CoreType,
    arena: &mut ParseArena,
) -> SpiceResult<(Option<Expression>, Option<Expression>)> {
    let Some(inner) = default_option_inner_type(value_type, arena) else {
        let encoder = settings
            .do_encode
            .then(|| expr_ident_path(arena, &["Spice", "dictToJson"]));
        let decoder = settings
            .do_decode
            .then(|| expr_ident_path(arena, &["Spice", "dictFromJson"]));
        let value_type_idx = arena.push_core_type(value_type.clone());
        return codecs_parameterize_codecs(&[value_type_idx], encoder, decoder, settings, arena);
    };
    let inner_type = arena.get_core_type(inner).clone();
    let (inner_encode, inner_decode) =
        codecs_generate_codecs_for(EncodeContext::Value, settings, &inner_type, arena)?;
    let partial = |func: &str, arg: Expression, arena: &mut ParseArena| {
        let func = expr_ident_path(arena, &["Spice", func]);
        expr_apply(
            func,
            vec![(ArgLabel::Nolabel, arg)],
            true,
            arena.dummy_loc(),
            arena,
        )
    };
    // OCaml builds both inner codecs before checking the settings
    // (`Option.get` on the one that is not generated never runs).
    let optional_value_encoder = inner_encode.map(|e| partial("optionToJson", e, arena));
    let value_decoder = inner_decode.map(|d| partial("optionFromJson", d, arena));
    let encoder = if settings.do_encode {
        Some(partial(
            "dictOptionalToJson",
            require_encoder(optional_value_encoder)?,
            arena,
        ))
    } else {
        None
    };
    let decoder = if settings.do_decode {
        Some(partial(
            "dictFromJson",
            require_decoder(value_decoder)?,
            arena,
        ))
    } else {
        None
    };
    Ok((encoder, decoder))
}

/// codecs.ml `apply_each`: a parameterized type's codec takes the codecs of
/// its type arguments one at a time (`t_encode(encoder_a)(encoder_b)`), as
/// `Structure.add_params` defines it, so they are applied one at a time.
fn apply_each(
    mut func: Expression,
    args: Vec<Option<Expression>>,
    require: fn(Option<Expression>) -> SpiceResult<Expression>,
    arena: &mut ParseArena,
) -> SpiceResult<Expression> {
    for arg in args {
        let arg = require(arg)?;
        func = expr_apply(
            func,
            vec![(ArgLabel::Nolabel, arg)],
            true,
            arena.dummy_loc(),
            arena,
        );
    }
    Ok(func)
}

fn codecs_parameterize_codecs(
    type_args: &[CoreTypeIdx],
    encoder_func: Option<Expression>,
    decoder_func: Option<Expression>,
    settings: GeneratorSettings,
    arena: &mut ParseArena,
) -> SpiceResult<(Option<Expression>, Option<Expression>)> {
    let type_args_resolved: Vec<CoreType> = type_args
        .iter()
        .map(|idx| arena.get_core_type(*idx).clone())
        .collect();
    let mut sub_encoders = Vec::new();
    let mut sub_decoders = Vec::new();
    for typ in type_args_resolved.iter() {
        let (enc, dec) = codecs_generate_codecs_for(EncodeContext::Value, settings, typ, arena)?;
        sub_encoders.push(enc);
        sub_decoders.push(dec);
    }

    let encoder = match encoder_func {
        None => None,
        Some(func) => Some(apply_each(func, sub_encoders, require_encoder, arena)?),
    };

    let decoder = match decoder_func {
        None => None,
        Some(func) => Some(apply_each(func, sub_decoders, require_decoder, arena)?),
    };

    Ok((encoder, decoder))
}

fn codecs_generate_codecs_for(
    context: EncodeContext,
    settings: GeneratorSettings,
    typ_ref: &CoreType,
    arena: &mut ParseArena,
) -> SpiceResult<(Option<Expression>, Option<Expression>)> {
    // Note: typ_ref may be either a directly-passed CoreType or one obtained from the arena.
    // All sub-types inside it that are indices need to be resolved through the arena.
    let typ = typ_ref;
    match &typ.ptyp_desc {
        CoreTypeDesc::Ptyp_any => Err("Can't generate codecs for `any` type".to_string()),
        CoreTypeDesc::Ptyp_arrow(inner) => {
            let (..) = **inner;
            Err("Can't generate codecs for function type".to_string())
        }
        CoreTypeDesc::Ptyp_package(_) => Err("Can't generate codecs for module type".to_string()),
        CoreTypeDesc::Ptyp_tuple(types) => {
            let types_vec: Vec<CoreType> = arena
                .type_list(*types)
                .iter()
                .map(|t| arena.get_core_type(*t).clone())
                .collect();
            let mut encoders = Vec::new();
            let mut decoders = Vec::new();
            for t in types_vec.iter() {
                let (enc, dec) =
                    codecs_generate_codecs_for(EncodeContext::Value, settings, t, arena)?;
                if settings.do_encode {
                    encoders.push(require_encoder(enc)?);
                }
                if settings.do_decode {
                    decoders.push(require_decoder(dec)?);
                }
            }
            let encoder = if settings.do_encode {
                Some(tuple_generate_encoder(encoders, arena))
            } else {
                None
            };
            let decoder = if settings.do_decode {
                Some(tuple_generate_decoder(decoders, arena))
            } else {
                None
            };
            Ok((encoder, decoder))
        }
        CoreTypeDesc::Ptyp_var(name) => Ok((
            if settings.do_encode {
                Some(expr_ident_dynamic(
                    arena,
                    format!("{}{}", ENCODER_VAR_PREFIX, arena.get_string(*name)),
                ))
            } else {
                None
            },
            if settings.do_decode {
                Some(expr_ident_dynamic(
                    arena,
                    format!("{}{}", DECODER_VAR_PREFIX, arena.get_string(*name)),
                ))
            } else {
                None
            },
        )),
        CoreTypeDesc::Ptyp_constr(inner) => {
            let (ref constr, ref type_args) = *inner;
            let custom_codec = get_attribute_by_name(&typ.ptyp_attributes, "spice.codec", arena);
            if matches!(custom_codec, Ok(None))
                && type_args.len() == 1
                && is_dict_identifier(constr.txt, arena)
            {
                let value_type = arena.get_core_type(arena.type_list(*type_args)[0]).clone();
                return codecs_generate_dict_codecs(settings, &value_type, arena);
            }
            let (encode, decode) = match custom_codec {
                Ok(Some(attr)) => {
                    let expr = get_expression_from_payload(attr, arena)?;
                    let encode_expr = if settings.do_encode {
                        let e_loc = arena.dummy_loc();
                        let e_pat = pat_var(arena, "e", e_loc);
                        let pat = pat_tuple(vec![e_pat, pat_any(arena)], arena);
                        let vb = ValueBinding {
                            pvb_jsx_component: None,
                            pvb_pat: arena.push_pat(pat),
                            pvb_expr: arena.push_expr(expr.clone()),
                            pvb_attributes: Attributes::new(),
                            pvb_loc: arena.dummy_loc(),
                        };
                        let body = expr_ident_path(arena, &["e"]);
                        Some(expr_let(RecFlag::Nonrecursive, vec![vb], body, arena))
                    } else {
                        None
                    };
                    let decode_expr = if settings.do_decode {
                        let d_loc = arena.dummy_loc();
                        let d_pat = pat_var(arena, "d", d_loc);
                        let pat = pat_tuple(vec![pat_any(arena), d_pat], arena);
                        let vb = ValueBinding {
                            pvb_jsx_component: None,
                            pvb_pat: arena.push_pat(pat),
                            pvb_expr: arena.push_expr(expr),
                            pvb_attributes: Attributes::new(),
                            pvb_loc: arena.dummy_loc(),
                        };
                        let body = expr_ident_path(arena, &["d"]);
                        Some(expr_let(RecFlag::Nonrecursive, vec![vb], body, arena))
                    } else {
                        None
                    };
                    (encode_expr, decode_expr)
                }
                Ok(None) => codecs_generate_constr_codecs(context, settings, constr, arena),
                Err(e) => return Err(e),
            };

            if type_args.is_empty() {
                Ok((encode, decode))
            } else {
                let type_args = arena.type_list(*type_args).to_vec();
                codecs_parameterize_codecs(&type_args, encode, decode, settings, arena)
            }
        }
        _ => Err("This syntax is not yet handled by spice".to_string()),
    }
}

fn codecs_generate_codecs(
    settings: GeneratorSettings,
    typ: &CoreType,
    arena: &mut ParseArena,
) -> SpiceResult<(Option<Expression>, Option<Expression>)> {
    codecs_generate_codecs_for(EncodeContext::Optional, settings, typ, arena)
}

fn codecs_generate_value_codecs(
    settings: GeneratorSettings,
    typ: &CoreType,
    arena: &mut ParseArena,
) -> SpiceResult<(Option<Expression>, Option<Expression>)> {
    codecs_generate_codecs_for(EncodeContext::Value, settings, typ, arena)
}

fn records_make_omittable_codecs(
    codecs: (Option<Expression>, Option<Expression>),
    arena: &mut ParseArena,
) -> (Option<Expression>, Option<Expression>) {
    let encode = codecs.0.map(|encoder| {
        expr_apply(
            expr_ident_spice_records(arena, "optionToJson"),
            vec![(ArgLabel::Nolabel, encoder)],
            true,
            arena.dummy_loc(),
            arena,
        )
    });
    let decode = codecs.1.map(|decoder| {
        expr_apply(
            expr_ident_spice_records(arena, "optionalFieldFromJson"),
            vec![(ArgLabel::Nolabel, decoder)],
            true,
            arena.dummy_loc(),
            arena,
        )
    });
    (encode, decode)
}

fn records_parse_decl(
    settings: GeneratorSettings,
    decl: &LabelDeclaration,
    arena: &mut ParseArena,
) -> SpiceResult<ParsedRecordField> {
    let default = match get_attribute_by_name(&decl.pld_attributes, "spice.default", arena) {
        Ok(Some(attr)) => Some(get_expression_from_payload(attr, arena)?),
        Ok(None) => None,
        Err(e) => return Err(e),
    };

    let key = match get_attribute_by_name(&decl.pld_attributes, "spice.key", arena) {
        Ok(Some(attr)) => get_expression_from_payload(attr, arena)?,
        Ok(None) => {
            let name_idx = decl.pld_name.txt;
            let name = extend_cow_lifetime(Cow::Borrowed(arena.get_string(name_idx)));
            arena.register_shareable_literal(name.as_ref());
            expr_constant(arena.string_constant(&name), arena)
        }
        Err(e) => return Err(e),
    };

    let optional_attr_names = ["ns.optional", "res.optional"];
    let mut is_optional = decl.pld_optional;
    if !is_optional {
        for attr_name in &optional_attr_names {
            if get_attribute_by_name(&decl.pld_attributes, attr_name, arena)?.is_some() {
                is_optional = true;
                break;
            }
        }
    }

    let is_option = check_option_type(&decl.pld_type, arena);

    let pld_type = arena.get_core_type(decl.pld_type).clone();
    let codecs = if is_optional {
        let codecs = codecs_generate_value_codecs(settings, &pld_type, arena)?;
        records_make_omittable_codecs(codecs, arena)
    } else if is_option {
        match &pld_type.ptyp_desc {
            CoreTypeDesc::Ptyp_constr(inner) => {
                let (_, args) = inner;
                let inner_type = arena.get_core_type(arena.type_list(*args)[0]).clone();
                let codecs = codecs_generate_value_codecs(settings, &inner_type, arena)?;
                records_make_omittable_codecs(codecs, arena)
            }
            _ => unreachable!("option type must be a type constructor"),
        }
    } else {
        codecs_generate_value_codecs(settings, &pld_type, arena)?
    };

    Ok(ParsedRecordField {
        name: decl.pld_name.txt,
        key,
        codecs,
        default,
        is_optional,
        is_option,
    })
}

fn records_generate_encoder(
    fields: &[ParsedRecordField],
    unboxed: bool,
    arena: &mut ParseArena,
) -> SpiceResult<Expression> {
    let field_v_idx = arena.spice_field_v();
    let field_v_loc = arena.dummy_loc();
    let v_pat = pat_var_idx(arena, field_v_idx, field_v_loc);

    if unboxed {
        let field = fields
            .first()
            .ok_or_else(|| "Internal spice error: missing field".to_string())?;
        let encoder = require_encoder(field.codecs.0.clone())?;
        let name_str = arena.get_string(field.name).to_string();
        let name_slice = [name_str.as_str()];
        let field_lid = lident_path_parse(arena, &name_slice);
        let field_v_expr = expr_ident_from_str_idx(arena, field_v_idx, field_v_loc);
        let field_expr = expr_field(field_v_expr, field_lid, arena);
        let applied = expr_apply(
            encoder,
            vec![(ArgLabel::Nolabel, field_expr)],
            false,
            arena.dummy_loc(),
            arena,
        );
        return Ok(expr_fun(ArgLabel::Nolabel, v_pat, applied, Some(1), arena));
    }

    let mut arr_items = Vec::with_capacity(fields.len());
    for field in fields {
        let encoder = require_encoder(field.codecs.0.clone())?;
        let name_str = arena.get_string(field.name).to_string();
        let name_slice = [name_str.as_str()];
        let field_lid = lident_path_parse(arena, &name_slice);
        let field_v_expr = expr_ident_from_str_idx(arena, field_v_idx, field_v_loc);
        let field_expr = expr_field(field_v_expr, field_lid, arena);
        let encoded = expr_apply(
            encoder,
            vec![(ArgLabel::Nolabel, field_expr)],
            false,
            arena.dummy_loc(),
            arena,
        );
        let tuple_expr = if field.is_optional || field.is_option {
            expr_tuple(vec![field.key.clone(), encoded], arena)
        } else {
            let some_expr = expr_construct_with_loc(
                {
                    let lident_name = arena.intern_string("Some");
                    arena.push_lident_from_idx(lident_name)
                },
                Some(encoded),
                arena.dummy_loc(),
                arena,
            );
            expr_tuple(vec![field.key.clone(), some_expr], arena)
        };
        arr_items.push(tuple_expr);
    }

    let arr_expr = expr_array(arr_items, arena);
    let filtered = expr_apply(
        expr_ident_spice_records(arena, "filterOptional"),
        vec![(ArgLabel::Nolabel, arr_expr)],
        false,
        arena.dummy_loc(),
        arena,
    );
    let dict_from_array = expr_apply(
        expr_ident_path(arena, &["Dict", "fromArray"]),
        vec![(ArgLabel::Nolabel, filtered)],
        false,
        arena.dummy_loc(),
        arena,
    );
    let json_object = expr_construct_with_loc(
        lident_path_static(arena, &["JSON", "Object"]),
        Some(dict_from_array),
        arena.dummy_loc(),
        arena,
    );
    let constrained = expr_constraint(json_object, ctyp_json_t_const(arena), arena);

    Ok(expr_fun(
        ArgLabel::Nolabel,
        v_pat,
        constrained,
        Some(1),
        arena,
    ))
}

fn records_generate_flat_decoder_expr(
    fields: &[ParsedRecordField],
    constructor_name: Option<StrIdx>,
    arena: &mut ParseArena,
) -> Expression {
    let dict_expr = expr_ident_path_mknoloc(arena, &["dict"]);
    let v_idx = arena.spice_field_v();
    arena.register_shareable_literal(" missing");

    let mut decode_exprs: Vec<Expression> = Vec::with_capacity(fields.len());

    for field in fields {
        let decode_expr = match &field.codecs.1 {
            Some(decode) => {
                let get_expr = expr_apply(
                    expr_ident_path(arena, &["Dict", "get"]),
                    vec![
                        (ArgLabel::Nolabel, dict_expr.clone()),
                        (ArgLabel::Nolabel, field.key.clone()),
                    ],
                    false,
                    arena.dummy_loc(),
                    arena,
                );
                let decode_applied = decode.clone();
                let opt_map = expr_apply(
                    expr_ident_path(arena, &["Option", "map"]),
                    vec![
                        (ArgLabel::Nolabel, get_expr),
                        (ArgLabel::Nolabel, decode_applied),
                    ],
                    false,
                    arena.dummy_loc(),
                    arena,
                );

                if field.is_optional {
                    match &field.default {
                        Some(d) => expr_apply(
                            expr_ident_path(arena, &["Option", "getOr"]),
                            vec![
                                (ArgLabel::Nolabel, opt_map.clone()),
                                (
                                    ArgLabel::Nolabel,
                                    expr_construct_with_loc(
                                        {
                                            let lident_name = arena.intern_string("Ok");
                                            arena.push_lident_from_idx(lident_name)
                                        },
                                        Some(d.clone()),
                                        arena.dummy_loc(),
                                        arena,
                                    ),
                                ),
                            ],
                            false,
                            arena.dummy_loc(),
                            arena,
                        ),
                        None => {
                            let ok_none = expr_construct_with_loc(
                                {
                                    let lident_name = arena.intern_string("Ok");
                                    arena.push_lident_from_idx(lident_name)
                                },
                                Some(expr_construct_with_loc(
                                    {
                                        let lident_name = arena.intern_string("None");
                                        arena.push_lident_from_idx(lident_name)
                                    },
                                    None,
                                    arena.dummy_loc(),
                                    arena,
                                )),
                                arena.dummy_loc(),
                                arena,
                            );
                            expr_apply(
                                expr_ident_path(arena, &["Option", "getOr"]),
                                vec![
                                    (ArgLabel::Nolabel, opt_map.clone()),
                                    (ArgLabel::Nolabel, ok_none),
                                ],
                                false,
                                arena.dummy_loc(),
                                arena,
                            )
                        }
                    }
                } else if field.is_option {
                    let fallback = match &field.default {
                        Some(d) => d.clone(),
                        None => expr_construct_with_loc(
                            {
                                let lident_name = arena.intern_string("None");
                                arena.push_lident_from_idx(lident_name)
                            },
                            None,
                            arena.dummy_loc(),
                            arena,
                        ),
                    };
                    let ok_default = expr_construct_with_loc(
                        {
                            let lident_name = arena.intern_string("Ok");
                            arena.push_lident_from_idx(lident_name)
                        },
                        Some(fallback),
                        arena.dummy_loc(),
                        arena,
                    );
                    expr_apply(
                        expr_ident_path(arena, &["Option", "getOr"]),
                        vec![
                            (ArgLabel::Nolabel, opt_map.clone()),
                            (ArgLabel::Nolabel, ok_default),
                        ],
                        false,
                        arena.dummy_loc(),
                        arena,
                    )
                } else if let Some(d) = &field.default {
                    let ok_default = expr_construct_with_loc(
                        {
                            let lident_name = arena.intern_string("Ok");
                            arena.push_lident_from_idx(lident_name)
                        },
                        Some(d.clone()),
                        arena.dummy_loc(),
                        arena,
                    );
                    expr_apply(
                        expr_ident_path(arena, &["Option", "getOr"]),
                        vec![
                            (ArgLabel::Nolabel, opt_map.clone()),
                            (ArgLabel::Nolabel, ok_default),
                        ],
                        false,
                        arena.dummy_loc(),
                        arena,
                    )
                } else {
                    let missing = expr_constant(arena.string_constant(" missing"), arena);
                    let key = field.key.clone();
                    let msg = expr_concat(arena, key, missing);
                    let v_loc = arena.dummy_loc();
                    let v_expr = expr_ident_from_str_idx(arena, v_idx, v_loc);
                    let err_expr = expr_spice_error_records(arena, msg, v_expr, None);
                    expr_apply(
                        expr_ident_path(arena, &["Option", "getOr"]),
                        vec![
                            (ArgLabel::Nolabel, opt_map.clone()),
                            (ArgLabel::Nolabel, err_expr),
                        ],
                        false,
                        arena.dummy_loc(),
                        arena,
                    )
                }
            }
            None => {
                let missing = expr_constant(arena.string_constant(" missing"), arena);
                let key = field.key.clone();
                let msg = expr_concat(arena, key, missing);
                let v_loc = arena.dummy_loc();
                let v_expr = expr_ident_from_str_idx(arena, v_idx, v_loc);
                expr_spice_error_records(arena, msg, v_expr, None)
            }
        };

        decode_exprs.push(decode_expr);
    }

    let mut record_fields = Vec::with_capacity(fields.len());
    for field in fields {
        let name_str = arena.get_string(field.name).to_string();
        let name_slice = [name_str.as_str()];
        let lid = lident_path_parse(arena, &name_slice);
        let var = field_var(arena, field.name);
        let var_str = arena.get_string(var).to_string();
        let expr = expr_ident_path_dynamic_mknoloc(arena, &[var_str.as_str()]);
        record_fields.push(ExpressionRecordField {
            lid: Located::new(lid, arena.none_loc()),
            expr: arena.push_expr(expr),
            opt: field.is_optional,
        });
    }
    let record = expr_record(record_fields, None, arena);
    let decoded = match constructor_name {
        Some(name) => expr_construct(arena.push_lident_from_idx(name), Some(record), arena),
        None => record,
    };
    let ok_expr = expr_construct_with_loc(
        {
            let lident_name = arena.intern_string("Ok");
            arena.push_lident_from_idx(lident_name)
        },
        Some(decoded),
        arena.dummy_loc(),
        arena,
    );
    let mut acc = ok_expr;
    for (field, decode_expr) in fields.iter().zip(decode_exprs).rev() {
        let ok_pat = pat_construct_with_loc(
            {
                let lident_name = arena.intern_string("Ok");
                arena.push_lident_from_idx(lident_name)
            },
            Some({
                let var = field_var(arena, field.name);
                pat_var_idx(arena, var, arena.none_loc())
            }),
            arena.none_loc(),
            arena,
        );
        let e_pat = pat_var(arena, "e", arena.none_loc());
        let decode_error_type = mk_type_constr(
            lident_path_parse(arena, &["Spice", "decodeError"]),
            vec![],
            arena,
        );
        let err_pat = pat_constraint(e_pat, decode_error_type, arena);
        let err_pat = pat_construct_with_loc(
            {
                let lident_name = arena.intern_string("Error");
                arena.push_lident_from_idx(lident_name)
            },
            Some(err_pat),
            arena.none_loc(),
            arena,
        );

        let e_expr = expr_ident_path(arena, &["e"]);
        let msg_expr = expr_field_with_loc(
            e_expr.clone(),
            {
                let lident_name = arena.intern_string("message");
                arena.push_lident_from_idx(lident_name)
            },
            arena.dummy_loc(),
            arena,
        );
        let val_expr = expr_field_with_loc(
            e_expr.clone(),
            {
                let lident_name = arena.intern_string("value");
                arena.push_lident_from_idx(lident_name)
            },
            arena.dummy_loc(),
            arena,
        );
        let field_key = field.key.clone();
        let error_path = expr_field_with_loc(
            e_expr,
            {
                let lident_name = arena.intern_string("path");
                arena.push_lident_from_idx(lident_name)
            },
            arena.dummy_loc(),
            arena,
        );
        let nested_path = expr_concat(arena, field_key, error_path);
        let dot = expr_constant_literal(arena, ".");
        let error_path = expr_concat(arena, dot, nested_path);
        let err_rhs = expr_spice_error_records(arena, msg_expr, val_expr, Some(error_path));

        acc = expr_match(
            decode_expr,
            vec![case(ok_pat, acc, arena), case(err_pat, err_rhs, arena)],
            arena,
        );
    }

    acc
}

fn records_generate_decoder(
    fields: &[ParsedRecordField],
    unboxed: bool,
    arena: &mut ParseArena,
) -> SpiceResult<Expression> {
    if unboxed {
        let field = fields
            .first()
            .ok_or_else(|| "Internal spice error: missing field".to_string())?;
        let decoder = require_decoder(field.codecs.1.clone())?;

        let map_v_idx = arena.spice_field_v();
        let map_v_loc = arena.dummy_loc();
        let map_v_pat = pat_var_idx(arena, map_v_idx, map_v_loc);

        let name_str = arena.get_string(field.name).to_string();
        let name_slice = [name_str.as_str()];
        let field_lid = lident_path_parse(arena, &name_slice);
        let v_expr = make_ident_expr(arena, "v");
        let record_fields = vec![ExpressionRecordField {
            lid: Located::new(field_lid, arena.none_loc()),
            expr: arena.push_expr(v_expr),
            opt: field.is_optional,
        }];
        let record_expr = expr_record(record_fields, None, arena);

        let inner_fun = expr_fun(ArgLabel::Nolabel, map_v_pat, record_expr, Some(1), arena);
        let map_expr = expr_apply(
            expr_ident_path(arena, &["Result", "map"]),
            vec![
                (
                    ArgLabel::Nolabel,
                    expr_apply(
                        decoder,
                        vec![(
                            ArgLabel::Nolabel,
                            expr_ident_from_str_idx(arena, map_v_idx, map_v_loc),
                        )],
                        false,
                        arena.dummy_loc(),
                        arena,
                    ),
                ),
                (ArgLabel::Nolabel, inner_fun),
            ],
            false,
            arena.dummy_loc(),
            arena,
        );
        return Ok(expr_fun(
            ArgLabel::Nolabel,
            pat_var_idx(arena, map_v_idx, map_v_loc),
            map_expr,
            Some(1),
            arena,
        ));
    }

    let v_idx = arena.spice_field_v();
    let v_loc = arena.dummy_loc();
    let v_pat = pat_var_idx(arena, v_idx, v_loc);
    let json_expr = expr_ident_from_str_idx(arena, v_idx, v_loc);
    let json_obj_pat = pat_construct_with_loc(
        lident_path_static(arena, &["JSON", "Object"]),
        Some(pat_var_dummy(arena, "dict")),
        arena.dummy_loc(),
        arena,
    );
    let not_object = expr_constant_literal(arena, "Not an object");
    let error_expr = expr_spice_error_records(arena, not_object, json_expr.clone(), None);

    let match_expr = expr_match(
        expr_constraint(json_expr.clone(), ctyp_json_t(arena), arena),
        vec![
            case(
                json_obj_pat,
                records_generate_flat_decoder_expr(fields, None, arena),
                arena,
            ),
            case(pat_any(arena), error_expr, arena),
        ],
        arena,
    );

    Ok(expr_fun(
        ArgLabel::Nolabel,
        v_pat,
        match_expr,
        Some(1),
        arena,
    ))
}

fn records_generate_codecs(
    settings: GeneratorSettings,
    decls: &[LabelDeclaration],
    unboxed: bool,
    arena: &mut ParseArena,
) -> SpiceResult<(Option<Expression>, Option<Expression>)> {
    let parsed: Vec<ParsedRecordField> = decls
        .iter()
        .map(|d| records_parse_decl(settings, d, arena))
        .collect::<Result<Vec<_>, _>>()?;

    let encoder = if settings.do_encode {
        Some(records_generate_encoder(&parsed, unboxed, arena)?)
    } else {
        None
    };
    let decoder = if settings.do_decode {
        Some(records_generate_decoder(&parsed, unboxed, arena)?)
    } else {
        None
    };
    Ok((encoder, decoder))
}

/// records.ml `generate_inline_record_encoder_expr ?leading_entries`.
fn records_generate_inline_encoder_expr(
    settings: GeneratorSettings,
    decls: &[LabelDeclaration],
    leading_entries: Vec<Expression>,
    arena: &mut ParseArena,
) -> SpiceResult<Expression> {
    let fields = decls
        .iter()
        .map(|decl| records_parse_decl(settings, decl, arena))
        .collect::<Result<Vec<_>, _>>()?;
    let mut arr_items = leading_entries;
    arr_items.reserve(fields.len());
    for field in &fields {
        let encoder = require_encoder(field.codecs.0.clone())?;
        let var = field_var(arena, field.name);
        let field_expr = expr_ident_from_str_idx(arena, var, arena.none_loc());
        let encoded = expr_apply(
            encoder,
            vec![(ArgLabel::Nolabel, field_expr)],
            false,
            arena.dummy_loc(),
            arena,
        );
        let value = if field.is_optional || field.is_option {
            encoded
        } else {
            expr_construct_with_loc(
                {
                    let lident_name = arena.intern_string("Some");
                    arena.push_lident_from_idx(lident_name)
                },
                Some(encoded),
                arena.dummy_loc(),
                arena,
            )
        };
        let key = field.key.clone();
        arr_items.push(expr_tuple(vec![key, value], arena));
    }

    let arr_expr = expr_array(arr_items, arena);
    let filtered = expr_apply(
        expr_ident_spice_records(arena, "filterOptional"),
        vec![(ArgLabel::Nolabel, arr_expr)],
        false,
        arena.dummy_loc(),
        arena,
    );
    let dict = expr_apply(
        expr_ident_path(arena, &["Dict", "fromArray"]),
        vec![(ArgLabel::Nolabel, filtered)],
        false,
        arena.dummy_loc(),
        arena,
    );
    let object = expr_construct_with_loc(
        lident_path_static(arena, &["JSON", "Object"]),
        Some(dict),
        arena.dummy_loc(),
        arena,
    );
    Ok(expr_constraint(object, ctyp_json_t_const(arena), arena))
}

fn records_generate_inline_decoder_expr(
    settings: GeneratorSettings,
    decls: &[LabelDeclaration],
    constructor_name: StrIdx,
    arena: &mut ParseArena,
) -> SpiceResult<Expression> {
    let fields = decls
        .iter()
        .map(|decl| records_parse_decl(settings, decl, arena))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(records_generate_flat_decoder_expr(
        &fields,
        Some(constructor_name),
        arena,
    ))
}

fn variants_prefix_inline_payload_error(decoded: Expression, arena: &mut ParseArena) -> Expression {
    arena.register_shareable_literal("[1]");
    let index = expr_constant(arena.string_constant("[1]"), arena);
    prefix_decode_error_path(decoded, index, arena)
}

/// `match decoded with Ok v -> Ok v | Error (e : Spice.decodeError) ->
/// Error {...e, path: prefix ++ e.path}`.
fn prefix_decode_error_path(
    decoded: Expression,
    prefix: Expression,
    arena: &mut ParseArena,
) -> Expression {
    let ok_pattern = pat_construct_with_loc(
        {
            let name = arena.intern_string("Ok");
            arena.push_lident_from_idx(name)
        },
        Some(pat_var_dummy(arena, "v")),
        arena.dummy_loc(),
        arena,
    );
    let ok_value = expr_construct_with_loc(
        {
            let name = arena.intern_string("Ok");
            arena.push_lident_from_idx(name)
        },
        Some(expr_ident_path(arena, &["v"])),
        arena.dummy_loc(),
        arena,
    );

    let error_pattern = pat_constraint(
        pat_var_dummy(arena, "e"),
        {
            // `[%expr ...]`: every location is the quotation's.
            let lid = lident_path_parse(arena, &["Spice", "decodeError"]);
            let loc = arena.dummy_loc();
            mk_type_constr_with_lid_loc(lid, loc, vec![], arena)
        },
        arena,
    );
    let error_pattern = pat_construct_with_loc(
        {
            let name = arena.intern_string("Error");
            arena.push_lident_from_idx(name)
        },
        Some(error_pattern),
        arena.dummy_loc(),
        arena,
    );
    let e_value = expr_ident_path(arena, &["e"]);
    let previous_path = expr_field_with_loc(
        e_value.clone(),
        {
            let name = arena.intern_string("path");
            arena.push_lident_from_idx(name)
        },
        arena.dummy_loc(),
        arena,
    );
    let path = expr_concat(arena, prefix, previous_path);
    let path_lid = {
        let name = arena.intern_string("path");
        arena.push_lident_from_idx(name)
    };
    let error_record = expr_record(
        vec![ExpressionRecordField {
            lid: Located::new(path_lid, arena.dummy_loc()),
            expr: arena.push_expr(path),
            opt: false,
        }],
        Some(e_value),
        arena,
    );
    let error_value = expr_construct_with_loc(
        {
            let name = arena.intern_string("Error");
            arena.push_lident_from_idx(name)
        },
        Some(error_record),
        arena.dummy_loc(),
        arena,
    );

    expr_match(
        decoded,
        vec![
            case(ok_pattern, ok_value, arena),
            case(error_pattern, error_value, arena),
        ],
        arena,
    )
}

fn variants_parse_decl(
    decl: &crate::parser::ast::ConstructorDeclaration,
    arena: &mut ParseArena,
) -> SpiceResult<ParsedVariantDecl> {
    let name = decl.pcd_name.txt;
    let name_literal = name;
    let (alias, has_attr_as) = match get_attribute_by_name(&decl.pcd_attributes, "spice.as", arena)
    {
        Ok(Some(attr)) => (get_expression_from_payload(attr, arena)?, true),
        Ok(None) => {
            let name_str = extend_cow_lifetime(Cow::Borrowed(arena.get_string(name_literal)));
            (
                expr_constant(arena.string_constant(&name_str), arena),
                false,
            )
        }
        Err(e) => return Err(e),
    };

    Ok(ParsedVariantDecl {
        name,
        name_literal,
        alias,
        has_attr_as,
        constr_decl: decl.clone(),
    })
}

/// variants.ml `generate_inline_record_payload_pattern`.
fn variants_inline_record_payload_pattern(
    fields: &[LabelDeclaration],
    loc: LocIdx,
    arena: &mut ParseArena,
) -> Pattern {
    let mut pattern_fields = Vec::with_capacity(fields.len());
    for field in fields {
        let field_name = field.pld_name.txt;
        let var = field_var(arena, field_name);
        let variable = pat_var_idx_with_loc(arena, var, field.pld_name.loc);
        pattern_fields.push(PatternRecordField {
            // `lid txt`: no location.
            lid: Located::new(arena.push_lident_from_idx(field_name), arena.none_loc()),
            pat: arena.push_pat(variable),
            opt: field.pld_optional,
        });
    }
    // `Pat.record` at the default location.
    let _ = loc;
    Pattern {
        ppat_desc: PatternDesc::Ppat_record(Box::new((
            arena.push_pat_field_list(&pattern_fields),
            ClosedFlag::Closed,
            None,
        ))),
        ppat_loc: arena.dummy_loc(),
        ppat_attributes: Attributes::new(),
    }
}

fn variants_generate_encoder_case(
    settings: GeneratorSettings,
    unboxed: bool,
    has_attr_as: bool,
    decl: &ParsedVariantDecl,
    arena: &mut ParseArena,
) -> SpiceResult<Case> {
    let pcd_loc = arena.clone_loc(decl.constr_decl.pcd_loc);

    let json_expr = match alias_constant(&decl.alias, arena) {
        Some(constant) => match constant {
            Constant::String(_) => expr_construct_with_loc(
                lident_path_static(arena, &["JSON", "String"]),
                Some(decl.alias.clone()),
                arena.dummy_loc(),
                arena,
            ),
            Constant::Float(_, _) | Constant::Integer(_, _) => expr_construct_with_loc(
                lident_path_static(arena, &["JSON", "Number"]),
                Some(decl.alias.clone()),
                arena.dummy_loc(),
                arena,
            ),
            _ => return Err("cannot find a name??!".to_string()),
        },
        _ => return Err("cannot find a name???".to_string()),
    };

    let (lhs_vars, rhs) = match &decl.constr_decl.pcd_args {
        crate::parser::ast::ConstructorArguments::Pcstr_tuple(args) => {
            let lhs_vars = match args.len() {
                0 => None,
                1 => Some(pat_var_none(arena, "v0")),
                _ => {
                    let mut vars = Vec::with_capacity(args.len());
                    for i in 0..args.len() {
                        vars.push(pat_var_dynamic(arena, &format!("v{}", i), pcd_loc));
                    }
                    Some(pat_tuple(vars, arena))
                }
            };

            let args_resolved: Vec<CoreType> = args
                .iter()
                .map(|idx| arena.get_core_type(*idx).clone())
                .collect();
            let mut rhs_list = Vec::new();
            rhs_list.push(json_expr.clone());
            for (i, arg) in args_resolved.iter().enumerate() {
                let (enc, _) = codecs_generate_value_codecs(settings, arg, arena)?;
                let encoder = require_encoder(enc)?;
                let v_expr = expr_ident_dynamic(arena, format!("v{}", i));
                let applied = expr_apply(
                    encoder,
                    vec![(ArgLabel::Nolabel, v_expr)],
                    false,
                    pcd_loc,
                    arena,
                );
                rhs_list.push(applied);
            }

            let rhs = if unboxed {
                rhs_list
                    .get(1)
                    .cloned()
                    .unwrap_or_else(|| json_expr.clone())
            } else if has_attr_as {
                json_expr.clone()
            } else {
                let arr = expr_array(rhs_list, arena);
                expr_construct_with_loc(
                    lident_path_static(arena, &["JSON", "Array"]),
                    Some(arr),
                    arena.dummy_loc(),
                    arena,
                )
            };
            (lhs_vars, rhs)
        }
        crate::parser::ast::ConstructorArguments::Pcstr_record(fields) => {
            let payload_pattern = variants_inline_record_payload_pattern(fields, pcd_loc, arena);
            let payload = records_generate_inline_encoder_expr(settings, fields, vec![], arena)?;
            let rhs = if unboxed {
                payload.clone()
            } else if has_attr_as {
                json_expr.clone()
            } else {
                let arr = expr_array(vec![json_expr.clone(), payload], arena);
                expr_construct_with_loc(
                    lident_path_static(arena, &["JSON", "Array"]),
                    Some(arr),
                    arena.dummy_loc(),
                    arena,
                )
            };
            (Some(payload_pattern), rhs)
        }
    };

    let constructor_name = arena.get_string(decl.constr_decl.pcd_name.txt).to_string();
    let constructor_name_idx = arena.push_string(constructor_name);
    let pat = pat_construct(
        arena.push_lident_from_idx(constructor_name_idx),
        lhs_vars,
        arena,
    );

    Ok(Case {
        pc_bar: None,
        pc_lhs: arena.push_pat(pat),
        pc_guard: None,
        pc_rhs: arena.push_expr(rhs),
    })
}

fn variants_generate_decode_success_case(
    num_args: usize,
    constructor_name: StrIdx,
    arena: &mut ParseArena,
) -> Case {
    let mut pats = Vec::with_capacity(num_args);
    for i in 0..num_args {
        let v_pat = pat_var_dynamic(arena, &format!("v{}", i), arena.none_loc());
        pats.push(pat_construct_with_loc(
            {
                let lident_name = arena.intern_string("Ok");
                arena.push_lident_from_idx(lident_name)
            },
            Some(v_pat),
            arena.dummy_loc(),
            arena,
        ));
    }
    let lhs = tuple_or_singleton_pat(pats, arena);

    let mut exprs = Vec::with_capacity(num_args);
    for i in 0..num_args {
        exprs.push(expr_ident_dynamic(arena, format!("v{}", i)));
    }
    let payload = tuple_or_singleton_expr(exprs, arena);
    let constructor_name = arena.get_string(constructor_name).to_string();
    let constructor_name_idx = arena.push_string(constructor_name);
    let ctor = expr_construct(
        arena.push_lident_from_idx(constructor_name_idx),
        Some(payload),
        arena,
    );
    let ok_expr = expr_construct_with_loc(
        {
            let lident_name = arena.intern_string("Ok");
            arena.push_lident_from_idx(lident_name)
        },
        Some(ctor),
        arena.dummy_loc(),
        arena,
    );

    case(lhs, ok_expr, arena)
}

fn variants_generate_arg_decoder(
    settings: GeneratorSettings,
    args: &[CoreTypeIdx],
    constructor_name: StrIdx,
    arena: &mut ParseArena,
) -> SpiceResult<Expression> {
    let args_resolved: Vec<CoreType> = args
        .iter()
        .map(|idx| arena.get_core_type(*idx).clone())
        .collect();
    let num_args = args_resolved.len();

    let mut decode_exprs = Vec::with_capacity(num_args);
    for (i, arg) in args_resolved.iter().enumerate() {
        let (_, dec) = codecs_generate_value_codecs(settings, arg, arena)?;
        let decoder = require_decoder(dec)?;
        let idx_expr = expr_constant(
            Constant::Integer(arena.intern_string(&(i + 1).to_string()), None),
            arena,
        );
        let arg_expr = expr_apply(
            expr_ident_path(arena, &["Array", "getUnsafe"]),
            vec![
                (ArgLabel::Nolabel, expr_ident_path(arena, &["json_arr"])),
                (ArgLabel::Nolabel, idx_expr),
            ],
            false,
            arena.dummy_loc(),
            arena,
        );
        let applied = expr_apply(
            decoder,
            vec![(ArgLabel::Nolabel, arg_expr)],
            false,
            arena.dummy_loc(),
            arena,
        );
        decode_exprs.push(applied);
    }

    let tuple_expr = tuple_or_singleton_expr(decode_exprs, arena);

    let mut cases = Vec::new();
    cases.push(variants_generate_decode_success_case(
        num_args,
        constructor_name,
        arena,
    ));
    for i in 0..num_args {
        cases.push(generate_error_case(num_args, i, true, arena));
    }

    Ok(expr_match(tuple_expr, cases, arena))
}

fn variants_generate_decoder_case(
    settings: GeneratorSettings,
    decl: &ParsedVariantDecl,
    arena: &mut ParseArena,
) -> SpiceResult<Case> {
    let name_idx = decl.name;
    let name_literal_idx = decl.name_literal;
    match &decl.constr_decl.pcd_args {
        crate::parser::ast::ConstructorArguments::Pcstr_tuple(args) => {
            let arg_len = expr_constant(
                Constant::Integer(arena.intern_string(&(args.len() + 1).to_string()), None),
                arena,
            );
            let decoded = if args.is_empty() {
                let constructor_name = arena.get_string(name_idx).to_string();
                let constructor_name_idx = arena.push_string(constructor_name);
                let ctor = expr_construct(
                    arena.push_lident_from_idx(constructor_name_idx),
                    None,
                    arena,
                );
                expr_construct_with_loc(
                    {
                        let lident_name = arena.intern_string("Ok");
                        arena.push_lident_from_idx(lident_name)
                    },
                    Some(ctor),
                    arena.dummy_loc(),
                    arena,
                )
            } else {
                variants_generate_arg_decoder(settings, args, name_idx, arena)?
            };

            let name_const = extend_cow_lifetime(Cow::Borrowed(arena.get_string(name_literal_idx)));
            let json_str_pat = pat_construct_with_loc(
                lident_path_static(arena, &["JSON", "String"]),
                Some(Pattern {
                    ppat_desc: PatternDesc::Ppat_constant(arena.string_constant(&name_const)),
                    ppat_loc: arena.dummy_loc(),
                    ppat_attributes: Attributes::new(),
                }),
                arena.none_loc(),
                arena,
            );

            let json_arr_expr = expr_ident_path(arena, &["json_arr"]);
            let len_expr = expr_apply(
                expr_ident_path(arena, &["Array", "length"]),
                vec![(ArgLabel::Nolabel, json_arr_expr)],
                false,
                arena.dummy_loc(),
                arena,
            );
            let cond = expr_not_equal(arena, len_expr, arg_len);

            let v_expr = expr_ident_path(arena, &["v"]);
            let invalid_msg =
                expr_constant_literal(arena, "Invalid number of arguments to variant constructor");
            let err_expr = expr_spice_error_variants(arena, invalid_msg, v_expr, None);
            let rhs = expr_ifthenelse(cond, err_expr, Some(decoded), arena);

            Ok(case(json_str_pat, rhs, arena))
        }
        crate::parser::ast::ConstructorArguments::Pcstr_record(fields) => {
            let arg_len = expr_constant(Constant::Integer(arena.intern_string("2"), None), arena);
            let payload_value = expr_apply(
                expr_ident_path(arena, &["Array", "getUnsafe"]),
                vec![
                    (ArgLabel::Nolabel, expr_ident_path(arena, &["json_arr"])),
                    (
                        ArgLabel::Nolabel,
                        expr_constant(Constant::Integer(arena.intern_string("1"), None), arena),
                    ),
                ],
                false,
                arena.dummy_loc(),
                arena,
            );
            let payload_expr = expr_ident_path(arena, &["v"]);
            let object_pattern = pat_construct_with_loc(
                lident_path_static(arena, &["JSON", "Object"]),
                Some(pat_var_dummy(arena, "dict")),
                arena.dummy_loc(),
                arena,
            );
            let decoded = records_generate_inline_decoder_expr(settings, fields, decl.name, arena)?;
            let not_object_message = expr_constant_literal(arena, "Not an object");
            let not_object =
                expr_spice_error_variants(arena, not_object_message, payload_expr.clone(), None);
            let payload_match = expr_match(
                expr_constraint(payload_expr, ctyp_json_t(arena), arena),
                vec![
                    case(object_pattern, decoded, arena),
                    case(pat_any(arena), not_object, arena),
                ],
                arena,
            );
            let payload_pattern = pat_var_dummy(arena, "v");
            let payload_pattern = arena.push_pat(payload_pattern);
            let decoded = expr_let(
                RecFlag::Nonrecursive,
                vec![ValueBinding {
                    pvb_jsx_component: None,
                    pvb_pat: payload_pattern,
                    pvb_expr: arena.push_expr(payload_value),
                    pvb_attributes: Attributes::new(),
                    pvb_loc: arena.dummy_loc(),
                }],
                payload_match,
                arena,
            );
            let decoded = variants_prefix_inline_payload_error(decoded, arena);

            let name_const = extend_cow_lifetime(Cow::Borrowed(arena.get_string(name_literal_idx)));
            let json_str_pat = pat_construct_with_loc(
                lident_path_static(arena, &["JSON", "String"]),
                Some(Pattern {
                    ppat_desc: PatternDesc::Ppat_constant(arena.string_constant(&name_const)),
                    ppat_loc: arena.dummy_loc(),
                    ppat_attributes: Attributes::new(),
                }),
                arena.none_loc(),
                arena,
            );
            let len_expr = expr_apply(
                expr_ident_path(arena, &["Array", "length"]),
                vec![(ArgLabel::Nolabel, expr_ident_path(arena, &["json_arr"]))],
                false,
                arena.dummy_loc(),
                arena,
            );
            let cond = expr_not_equal(arena, len_expr, arg_len);
            let invalid_message =
                expr_constant_literal(arena, "Invalid number of arguments to variant constructor");
            let whole_value = expr_ident_path(arena, &["v"]);
            let err_expr = expr_spice_error_variants(arena, invalid_message, whole_value, None);
            Ok(case(
                json_str_pat,
                expr_ifthenelse(cond, err_expr, Some(decoded), arena),
                arena,
            ))
        }
    }
}

fn variants_generate_decoder_case_attr(
    is_string: bool,
    settings: GeneratorSettings,
    decl: &ParsedVariantDecl,
    arena: &mut ParseArena,
) -> SpiceResult<Option<(Expression, Expression)>> {
    match &decl.constr_decl.pcd_args {
        crate::parser::ast::ConstructorArguments::Pcstr_tuple(args) => {
            let const_opt = if is_string {
                get_string_from_expression(&decl.alias, arena)?
            } else {
                get_float_from_expression(&decl.alias, arena)?
            };
            let const_value = match const_opt {
                Some(c) => c,
                None => return Ok(None),
            };

            let decoded = if args.is_empty() {
                let constructor_name = arena.get_string(decl.name).to_string();
                let constructor_name_idx = arena.push_string(constructor_name);
                let ctor = expr_construct(
                    arena.push_lident_from_idx(constructor_name_idx),
                    None,
                    arena,
                );
                expr_construct_with_loc(
                    {
                        let lident_name = arena.intern_string("Ok");
                        arena.push_lident_from_idx(lident_name)
                    },
                    Some(ctor),
                    arena.dummy_loc(),
                    arena,
                )
            } else {
                variants_generate_arg_decoder(settings, args, decl.name, arena)?
            };

            let const_expr = expr_constant(const_value, arena);
            let str_expr = expr_ident_path(arena, &["str_or_num"]);
            let if_expr = expr_equal(arena, const_expr, str_expr);
            Ok(Some((if_expr, decoded)))
        }
        crate::parser::ast::ConstructorArguments::Pcstr_record(_) => {
            Err("This syntax is not yet implemented by spice".to_string())
        }
    }
}

fn variants_generate_unboxed_decode(
    settings: GeneratorSettings,
    decl: &crate::parser::ast::ConstructorDeclaration,
    arena: &mut ParseArena,
) -> SpiceResult<Option<Expression>> {
    match &decl.pcd_args {
        crate::parser::ast::ConstructorArguments::Pcstr_tuple(args) => {
            if args.len() != 1 {
                return Err("Expected exactly one type argument".to_string());
            }
            let arg0 = arena.get_core_type(args[0]).clone();
            let (_, dec) = codecs_generate_value_codecs(settings, &arg0, arena)?;
            let decoder = match dec {
                Some(decoder) => decoder,
                None => return Ok(None),
            };
            let map_v_idx = arena.spice_runtime_v();
            let map_v_loc = arena.dummy_loc();
            let map_v_expr = expr_ident_from_str_idx(arena, map_v_idx, map_v_loc);
            let map_v_pat = pat_var_idx(arena, map_v_idx, map_v_loc);
            let ctor_name = decl.pcd_name.txt;
            let ctor_name = arena.get_string(ctor_name).to_string();
            let ctor_name_idx = arena.push_string(ctor_name);
            let ctor_expr = expr_construct(
                arena.push_lident_from_idx(ctor_name_idx),
                Some(map_v_expr),
                arena,
            );
            let inner_fun = expr_fun(ArgLabel::Nolabel, map_v_pat, ctor_expr, Some(1), arena);
            let map_expr = expr_apply(
                expr_ident_path(arena, &["Result", "map"]),
                vec![
                    (
                        ArgLabel::Nolabel,
                        expr_apply(
                            decoder,
                            vec![(ArgLabel::Nolabel, expr_ident_path(arena, &["v"]))],
                            false,
                            arena.dummy_loc(),
                            arena,
                        ),
                    ),
                    (ArgLabel::Nolabel, inner_fun),
                ],
                false,
                arena.dummy_loc(),
                arena,
            );
            Ok(Some(expr_fun(
                ArgLabel::Nolabel,
                pat_var_dummy(arena, "v"),
                map_expr,
                Some(1),
                arena,
            )))
        }
        // variants.ml `generate_unboxed_inline_record_decoder`.
        crate::parser::ast::ConstructorArguments::Pcstr_record(fields) => {
            let record =
                records_generate_inline_decoder_expr(settings, fields, decl.pcd_name.txt, arena)?;
            let object_pat = pat_construct_with_loc(
                lident_path_static(arena, &["JSON", "Object"]),
                Some(pat_var_dummy(arena, "dict")),
                arena.dummy_loc(),
                arena,
            );
            let v = expr_ident_path(arena, &["v"]);
            let not_object = expr_constant_literal(arena, "Not an object");
            let error = expr_spice_error_variants(arena, not_object, v, None);
            let v = expr_ident_path(arena, &["v"]);
            let scrutinee = expr_constraint(v, ctyp_json_t(arena), arena);
            let match_expr = expr_match(
                scrutinee,
                vec![
                    case(object_pat, record, arena),
                    case(pat_any(arena), error, arena),
                ],
                arena,
            );
            Ok(Some(expr_fun(
                ArgLabel::Nolabel,
                pat_var_dummy(arena, "v"),
                match_expr,
                Some(1),
                arena,
            )))
        }
    }
}

/// variants.ml `generate_encoder`.
fn variants_generate_encoder(
    settings: GeneratorSettings,
    unboxed: bool,
    has_attr_as: bool,
    parsed: &[ParsedVariantDecl],
    arena: &mut ParseArena,
) -> SpiceResult<Expression> {
    let mut cases = Vec::new();
    for decl in parsed {
        cases.push(variants_generate_encoder_case(
            settings,
            unboxed,
            has_attr_as,
            decl,
            arena,
        )?);
    }
    let match_expr = expr_match(expr_ident_path(arena, &["v"]), cases, arena);
    let constrained = expr_constraint(match_expr, ctyp_json_t_const(arena), arena);
    Ok(expr_fun(
        ArgLabel::Nolabel,
        pat_var_dummy(arena, "v"),
        constrained,
        Some(1),
        arena,
    ))
}

fn variants_generate_codecs(
    settings: GeneratorSettings,
    constr_decls: &[crate::parser::ast::ConstructorDeclaration],
    unboxed: bool,
    arena: &mut ParseArena,
) -> SpiceResult<(Option<Expression>, Option<Expression>)> {
    let parsed: Vec<ParsedVariantDecl> = constr_decls
        .iter()
        .map(|d| variants_parse_decl(d, arena))
        .collect::<Result<Vec<_>, _>>()?;
    if let Some(serde_settings) = settings.serde {
        let cases = parsed
            .iter()
            .map(|decl| serde::variant_case(decl, arena))
            .collect::<Result<Vec<_>, _>>()?;
        let cases = if unboxed {
            serde::unboxed_cases(serde_settings.tag, cases)?
        } else {
            cases
        };
        let (encoder, decoder) = serde::generate_codecs(
            settings,
            serde_settings,
            serde_settings.tag,
            |arena| serde::variants_legacy_decoder(settings, &parsed, arena),
            &cases,
            arena,
        )?;
        let encoder = if serde_settings.legacy_write && settings.do_encode {
            // A constructor as the default spice encoding writes it: an array
            // led by the constructor's own name.
            let legacy: Vec<ParsedVariantDecl> = parsed
                .iter()
                .map(|decl| {
                    let name = arena.get_string(decl.name).to_string();
                    ParsedVariantDecl {
                        alias: expr_constant(arena.string_constant(&name), arena),
                        has_attr_as: false,
                        ..decl.clone()
                    }
                })
                .collect();
            Some(variants_generate_encoder(
                settings, false, false, &legacy, arena,
            )?)
        } else {
            encoder
        };
        return Ok((encoder, decoder));
    }
    for decl in constr_decls {
        serde::reject_flags(&decl.pcd_attributes, arena)?;
    }
    if unboxed && constr_decls.len() > 1 {
        return Err("An @unboxed variant with several constructors needs @spice.serde".to_string());
    }
    let count_has_attr = parsed.iter().filter(|v| v.has_attr_as).count();
    let has_attr_as = if count_has_attr > 0 {
        if count_has_attr == parsed.len() {
            true
        } else {
            return Err("Partial @spice.as usage is not allowed".to_string());
        }
    } else {
        false
    };

    let encoder = if settings.do_encode {
        Some(variants_generate_encoder(
            settings,
            unboxed,
            has_attr_as,
            &parsed,
            arena,
        )?)
    } else {
        None
    };

    let decoder = if settings.do_decode {
        if unboxed {
            let first_decl = constr_decls
                .first()
                .ok_or_else(|| "Internal spice error: missing constructor".to_string())?;
            variants_generate_unboxed_decode(settings, first_decl, arena)?
        } else if has_attr_as {
            let mut string_cases = Vec::new();
            let mut number_cases = Vec::new();
            for decl in &parsed {
                if let Some(pair) =
                    variants_generate_decoder_case_attr(true, settings, decl, arena)?
                {
                    string_cases.push(pair);
                }
                if let Some(pair) =
                    variants_generate_decoder_case_attr(false, settings, decl, arena)?
                {
                    number_cases.push(pair);
                }
            }

            let spice_prefix = arena.spice_variants_str();
            let decoder_switch = build_ifthenelse_with_prefix(arena, string_cases, spice_prefix);
            let decoder_switch_num =
                build_ifthenelse_with_prefix(arena, number_cases, spice_prefix);

            let json_expr = expr_ident_path(arena, &["v"]);
            let match_expr = expr_match(
                expr_constraint(json_expr.clone(), ctyp_json_t(arena), arena),
                vec![
                    case(
                        pat_construct_with_loc(
                            lident_path_static(arena, &["JSON", "String"]),
                            Some(pat_var_dummy(arena, "str_or_num")),
                            arena.dummy_loc(),
                            arena,
                        ),
                        decoder_switch,
                        arena,
                    ),
                    case(
                        pat_construct_with_loc(
                            lident_path_static(arena, &["JSON", "Number"]),
                            Some(pat_var_dummy(arena, "str_or_num")),
                            arena.dummy_loc(),
                            arena,
                        ),
                        decoder_switch_num,
                        arena,
                    ),
                    case(
                        pat_any(arena),
                        {
                            let not_string = expr_constant_literal(arena, "Not a JSONString");
                            expr_spice_error_variants(arena, not_string, json_expr, None)
                        },
                        arena,
                    ),
                ],
                arena,
            );
            Some(expr_fun(
                ArgLabel::Nolabel,
                pat_var_dummy(arena, "v"),
                match_expr,
                Some(1),
                arena,
            ))
        } else {
            let mut cases = Vec::new();
            for decl in &parsed {
                cases.push(variants_generate_decoder_case(settings, decl, arena)?);
            }
            let json_arr_expr = expr_ident_path(arena, &["json_arr"]);
            let head_expr = expr_apply(
                expr_ident_path(arena, &["Array", "getUnsafe"]),
                vec![
                    (ArgLabel::Nolabel, json_arr_expr.clone()),
                    (
                        ArgLabel::Nolabel,
                        expr_constant(Constant::Integer(arena.intern_string("0"), None), arena),
                    ),
                ],
                false,
                arena.dummy_loc(),
                arena,
            );
            let default_case = case(
                pat_any(arena),
                {
                    let invalid_ctor = expr_constant_literal(arena, "Invalid variant constructor");
                    expr_spice_error_variants(arena, invalid_ctor, head_expr.clone(), None)
                },
                arena,
            );
            cases.push(default_case);

            let decoder_switch = expr_match(head_expr, cases, arena);

            let json_expr = expr_ident_path(arena, &["v"]);
            let match_expr = expr_match(
                expr_constraint(json_expr.clone(), ctyp_json_t(arena), arena),
                vec![
                    case(
                        pat_construct_with_loc(
                            lident_path_static(arena, &["JSON", "Array"]),
                            Some(pat_array(vec![], arena)),
                            arena.dummy_loc(),
                            arena,
                        ),
                        {
                            let empty_array =
                                expr_constant_literal(arena, "Expected variant, found empty array");
                            expr_spice_error_variants(arena, empty_array, json_expr.clone(), None)
                        },
                        arena,
                    ),
                    case(
                        pat_construct_with_loc(
                            lident_path_static(arena, &["JSON", "Array"]),
                            Some(pat_var_dummy(arena, "json_arr")),
                            arena.dummy_loc(),
                            arena,
                        ),
                        decoder_switch,
                        arena,
                    ),
                    case(
                        pat_any(arena),
                        {
                            let not_variant = expr_constant_literal(arena, "Not a variant");
                            expr_spice_error_variants(arena, not_variant, json_expr, None)
                        },
                        arena,
                    ),
                ],
                arena,
            );
            Some(expr_fun(
                ArgLabel::Nolabel,
                pat_var_dummy(arena, "v"),
                match_expr,
                Some(1),
                arena,
            ))
        }
    } else {
        None
    };

    Ok((encoder, decoder))
}

/// A tag's payload groups as the v0 PPX bridge (`Ast_mapper_to0`) hands
/// them to this PPX: a single type stays itself, several become a tuple.
fn bridge_rtag_types(
    groups: &[crate::parser::ast::VariantTypeArgs],
    arena: &ParseArena,
) -> Vec<CoreType> {
    groups
        .iter()
        .map(|group| match group.txt.as_slice() {
            [typ] => arena.get_core_type(*typ).clone(),
            types => CoreType {
                ptyp_desc: CoreTypeDesc::Ptyp_tuple(arena.push_shared_type_list(types)),
                ptyp_loc: group.loc,
                ptyp_attributes: Attributes::new(),
            },
        })
        .collect()
}

fn polyvars_get_args(
    _loc: LocIdx,
    groups: &[crate::parser::ast::VariantTypeArgs],
    arena: &ParseArena,
) -> SpiceResult<Vec<CoreType>> {
    let core_types = bridge_rtag_types(groups, arena);
    match core_types.len() {
        0 => Ok(vec![]),
        1 => {
            let ct = &core_types[0];
            match &ct.ptyp_desc {
                CoreTypeDesc::Ptyp_tuple(types) => Ok(arena
                    .type_list(*types)
                    .iter()
                    .map(|idx| arena.get_core_type(*idx).clone())
                    .collect()),
                _ => Ok(vec![ct.clone()]),
            }
        }
        _ => Err(
            "This error shoudn't happen, means that the AST of your polyvariant is wrong"
                .to_string(),
        ),
    }
}

fn polyvars_parse_decl(
    row_field: &RowField,
    arena: &mut ParseArena,
) -> SpiceResult<ParsedPolyvariantField> {
    let name = match row_field {
        RowField::Rtag(tag, _, _, _) => tag.txt.clone(),
        _ => return Err("cannot get polymorphic variant constructor".to_string()),
    };

    let (alias, has_attr_as) = match row_field {
        RowField::Rtag(_, attrs, _, _) => match get_attribute_by_name(attrs, "spice.as", arena) {
            Ok(Some(attr)) => (get_expression_from_payload(attr, arena)?, true),
            Ok(None) => (expr_constant(arena.string_constant(&name), arena), false),
            Err(e) => return Err(e),
        },
        RowField::Rinherit(_) => {
            return Err("This syntax is not yet implemented by spice".to_string());
        }
    };

    Ok(ParsedPolyvariantField {
        name,
        alias,
        has_attr_as,
        row_field: row_field.clone(),
    })
}

fn polyvars_generate_encoder_case(
    settings: GeneratorSettings,
    unboxed: bool,
    has_attr_as: bool,
    row: &ParsedPolyvariantField,
    arena: &mut ParseArena,
) -> SpiceResult<Case> {
    let (json_expr, args) = match &row.row_field {
        RowField::Rtag(_, _, _, core_types) => {
            let json_expr = match alias_constant(&row.alias, arena) {
                Some(constant) => match constant {
                    Constant::String(_) => expr_construct_with_loc(
                        lident_path_static(arena, &["JSON", "String"]),
                        Some(row.alias.clone()),
                        arena.dummy_loc(),
                        arena,
                    ),
                    Constant::Float(_, _) => expr_construct_with_loc(
                        lident_path_static(arena, &["JSON", "Number"]),
                        Some(row.alias.clone()),
                        arena.dummy_loc(),
                        arena,
                    ),
                    _ => return Err("cannot find a name??".to_string()),
                },
                _ => return Err("cannot find a name??".to_string()),
            };
            let args = polyvars_get_args(arena.dummy_loc(), core_types, arena)?;
            (json_expr, args)
        }
        RowField::Rinherit(_arg) => {
            return Err("This syntax is not yet implemented by spice".to_string());
        }
    };

    let lhs_vars = match args.len() {
        0 => None,
        1 => Some(pat_var_none(arena, "v0")),
        _ => {
            let mut vars = Vec::with_capacity(args.len());
            for i in 0..args.len() {
                vars.push(pat_var_dynamic(
                    arena,
                    &format!("v{}", i),
                    arena.dummy_loc(),
                ));
            }
            Some(pat_tuple(vars, arena))
        }
    };

    let mut rhs_list = Vec::new();
    rhs_list.push(json_expr.clone());
    for (i, arg) in args.iter().enumerate() {
        let (enc, _) = codecs_generate_value_codecs(settings, arg, arena)?;
        let encoder = require_encoder(enc)?;
        let v_expr = expr_ident_dynamic(arena, format!("v{}", i));
        let applied = expr_apply(
            encoder,
            vec![(ArgLabel::Nolabel, v_expr)],
            false,
            arena.dummy_loc(),
            arena,
        );
        rhs_list.push(applied);
    }

    let rhs = if unboxed {
        rhs_list
            .get(1)
            .cloned()
            .unwrap_or_else(|| json_expr.clone())
    } else if has_attr_as {
        json_expr
    } else {
        let arr = expr_array(rhs_list, arena);
        expr_construct_with_loc(
            lident_path_static(arena, &["JSON", "Array"]),
            Some(arr),
            arena.dummy_loc(),
            arena,
        )
    };

    let pat = pat_variant(row.name.clone(), lhs_vars, arena);

    Ok(Case {
        pc_bar: None,
        pc_lhs: arena.push_pat(pat),
        pc_guard: None,
        pc_rhs: arena.push_expr(rhs),
    })
}

fn polyvars_generate_decode_success_case(
    num_args: usize,
    constructor_name: &str,
    arena: &mut ParseArena,
) -> Case {
    let mut pats = Vec::with_capacity(num_args);
    for i in 0..num_args {
        let v_pat = pat_var_dynamic(arena, &format!("v{}", i), arena.none_loc());
        pats.push(pat_construct_with_loc(
            {
                let lident_name = arena.intern_string("Ok");
                arena.push_lident_from_idx(lident_name)
            },
            Some(v_pat),
            arena.dummy_loc(),
            arena,
        ));
    }
    let lhs = tuple_or_singleton_pat(pats, arena);

    let mut exprs = Vec::with_capacity(num_args);
    for i in 0..num_args {
        exprs.push(expr_ident_dynamic(arena, format!("v{}", i)));
    }
    let payload = tuple_or_singleton_expr(exprs, arena);
    let ctor = expr_variant(
        Cow::Owned(constructor_name.to_string()),
        Some(payload),
        arena,
    );
    let ok_expr = expr_construct_with_loc(
        {
            let lident_name = arena.intern_string("Ok");
            arena.push_lident_from_idx(lident_name)
        },
        Some(ctor),
        arena.dummy_loc(),
        arena,
    );

    case(lhs, ok_expr, arena)
}

fn polyvars_generate_arg_decoder(
    settings: GeneratorSettings,
    args: &[CoreType],
    constructor_name: &str,
    arena: &mut ParseArena,
) -> SpiceResult<Expression> {
    let num_args = args.len();

    let mut decode_exprs = Vec::with_capacity(num_args);
    for (i, arg) in args.iter().enumerate() {
        let (_, dec) = codecs_generate_value_codecs(settings, arg, arena)?;
        let decoder = require_decoder(dec)?;
        let idx_expr = expr_constant(
            Constant::Integer(arena.intern_string(&(i + 1).to_string()), None),
            arena,
        );
        let arg_expr = expr_apply(
            expr_ident_path(arena, &["Array", "getUnsafe"]),
            vec![
                (ArgLabel::Nolabel, expr_ident_path(arena, &["json_arr"])),
                (ArgLabel::Nolabel, idx_expr),
            ],
            false,
            arena.dummy_loc(),
            arena,
        );
        let applied = expr_apply(
            decoder,
            vec![(ArgLabel::Nolabel, arg_expr)],
            false,
            arena.dummy_loc(),
            arena,
        );
        decode_exprs.push(applied);
    }

    let tuple_expr = tuple_or_singleton_expr(decode_exprs, arena);

    let mut cases = Vec::new();
    cases.push(polyvars_generate_decode_success_case(
        num_args,
        constructor_name,
        arena,
    ));
    for i in 0..num_args {
        cases.push(generate_error_case(num_args, i, true, arena));
    }

    Ok(expr_match(tuple_expr, cases, arena))
}

fn polyvars_generate_decoder_case(
    settings: GeneratorSettings,
    row_field: &RowField,
    arena: &mut ParseArena,
) -> SpiceResult<Case> {
    match row_field {
        RowField::Rtag(tag, _, _, core_types) => {
            let args = polyvars_get_args(arena.dummy_loc(), core_types, arena)?;
            let arg_len = expr_constant(
                Constant::Integer(arena.intern_string(&(args.len() + 1).to_string()), None),
                arena,
            );
            let decoded = if args.is_empty() {
                let ctor = expr_variant(tag.txt.clone(), None, arena);
                expr_construct_with_loc(
                    {
                        let lident_name = arena.intern_string("Ok");
                        arena.push_lident_from_idx(lident_name)
                    },
                    Some(ctor),
                    arena.dummy_loc(),
                    arena,
                )
            } else {
                polyvars_generate_arg_decoder(settings, &args, &tag.txt, arena)?
            };

            let tag_name = tag.txt.clone();
            let json_str_pat = pat_construct_with_loc(
                lident_path_static(arena, &["JSON", "String"]),
                Some(Pattern {
                    ppat_desc: PatternDesc::Ppat_constant(arena.string_constant(&tag_name)),
                    ppat_loc: arena.dummy_loc(),
                    ppat_attributes: Attributes::new(),
                }),
                arena.none_loc(),
                arena,
            );

            let json_arr_expr = expr_ident_path(arena, &["json_arr"]);
            let len_expr = expr_apply(
                expr_ident_path(arena, &["Array", "length"]),
                vec![(ArgLabel::Nolabel, json_arr_expr)],
                false,
                arena.dummy_loc(),
                arena,
            );
            let cond = expr_not_equal_strict(arena, len_expr, arg_len);

            let v_expr = expr_ident_path(arena, &["v"]);
            let invalid_msg = expr_constant_literal(
                arena,
                "Invalid number of arguments to polyvariant constructor",
            );
            let err_expr = expr_spice_error_polyvars(arena, invalid_msg, v_expr, None);
            let rhs = expr_ifthenelse(cond, err_expr, Some(decoded), arena);
            Ok(case(json_str_pat, rhs, arena))
        }
        RowField::Rinherit(_core_type) => {
            Err("This syntax is not yet implemented by spice".to_string())
        }
    }
}

fn polyvars_generate_decoder_case_attr(
    is_string: bool,
    settings: GeneratorSettings,
    row: &ParsedPolyvariantField,
    arena: &mut ParseArena,
) -> SpiceResult<Option<(Expression, Expression)>> {
    match &row.row_field {
        RowField::Rtag(tag, _, _, core_types) => {
            let args = polyvars_get_args(arena.dummy_loc(), core_types, arena)?;
            let const_opt = if is_string {
                get_string_from_expression(&row.alias, arena)?
            } else {
                get_float_from_expression(&row.alias, arena)?
            };
            let const_value = match const_opt {
                Some(c) => c,
                None => return Ok(None),
            };

            let decoded = if args.is_empty() {
                let ctor = expr_variant(tag.txt.clone(), None, arena);
                expr_construct_with_loc(
                    {
                        let lident_name = arena.intern_string("Ok");
                        arena.push_lident_from_idx(lident_name)
                    },
                    Some(ctor),
                    arena.dummy_loc(),
                    arena,
                )
            } else {
                polyvars_generate_arg_decoder(settings, &args, &tag.txt, arena)?
            };

            let const_expr = expr_constant(const_value, arena);
            let str_expr = expr_ident_path(arena, &["str_or_num"]);
            let if_expr = expr_equal(arena, const_expr, str_expr);
            Ok(Some((if_expr, decoded)))
        }
        RowField::Rinherit(_) => Err("This syntax is not yet implemented by spice".to_string()),
    }
}

fn polyvars_generate_unboxed_decode(
    settings: GeneratorSettings,
    row_field: &RowField,
    arena: &mut ParseArena,
) -> SpiceResult<Option<Expression>> {
    match row_field {
        RowField::Rtag(tag, _, _, args) => {
            let mut args = bridge_rtag_types(args, arena);
            if args.len() != 1 {
                return Err("Expected exactly one type argument".to_string());
            }
            let arg0 = args.pop().expect("one type argument");
            let (_, dec) = codecs_generate_value_codecs(settings, &arg0, arena)?;
            let decoder = match dec {
                Some(decoder) => decoder,
                None => return Ok(None),
            };
            let map_v_idx = arena.spice_runtime_v();
            let map_v_loc = arena.dummy_loc();
            let map_v_expr = expr_ident_from_str_idx(arena, map_v_idx, map_v_loc);
            let map_v_pat = pat_var_idx(arena, map_v_idx, map_v_loc);
            let ctor_expr = expr_construct(
                {
                    let lident_name = arena.intern_string(&tag.txt);
                    arena.push_lident_from_idx(lident_name)
                },
                Some(map_v_expr),
                arena,
            );
            let inner_fun = expr_fun(ArgLabel::Nolabel, map_v_pat, ctor_expr, Some(1), arena);
            let map_expr = expr_apply(
                expr_ident_path(arena, &["Result", "map"]),
                vec![
                    (
                        ArgLabel::Nolabel,
                        expr_apply(
                            decoder,
                            vec![(ArgLabel::Nolabel, expr_ident_path(arena, &["v"]))],
                            false,
                            arena.dummy_loc(),
                            arena,
                        ),
                    ),
                    (ArgLabel::Nolabel, inner_fun),
                ],
                false,
                arena.dummy_loc(),
                arena,
            );
            Ok(Some(expr_fun(
                ArgLabel::Nolabel,
                pat_var_dummy(arena, "v"),
                map_expr,
                Some(1),
                arena,
            )))
        }
        RowField::Rinherit(_core_type) => {
            Err("This syntax is not yet implemented by spice".to_string())
        }
    }
}

/// polyvariants.ml `generate_encoder`.
fn polyvars_generate_encoder(
    settings: GeneratorSettings,
    unboxed: bool,
    has_attr_as: bool,
    parsed: &[ParsedPolyvariantField],
    arena: &mut ParseArena,
) -> SpiceResult<Expression> {
    let mut cases = Vec::new();
    for row in parsed {
        cases.push(polyvars_generate_encoder_case(
            settings,
            unboxed,
            has_attr_as,
            row,
            arena,
        )?);
    }
    let match_expr = expr_match(expr_ident_path(arena, &["v"]), cases, arena);
    Ok(expr_fun(
        ArgLabel::Nolabel,
        pat_var_dummy(arena, "v"),
        match_expr,
        Some(1),
        arena,
    ))
}

fn polyvars_generate_codecs(
    settings: GeneratorSettings,
    row_fields: &[RowField],
    unboxed: bool,
    arena: &mut ParseArena,
) -> SpiceResult<(Option<Expression>, Option<Expression>)> {
    let parsed: Vec<ParsedPolyvariantField> = row_fields
        .iter()
        .map(|r| polyvars_parse_decl(r, arena))
        .collect::<Result<Vec<_>, _>>()?;
    if let Some(serde_settings) = settings.serde {
        if serde_settings.tag.is_some() {
            return Err("@tag doesn't apply to polymorphic variants".to_string());
        }
        if unboxed {
            return Err("@spice.serde can't be combined with @unboxed".to_string());
        }
        let cases = parsed
            .iter()
            .map(|field| serde::polyvariant_case(field, arena))
            .collect::<Result<Vec<_>, _>>()?;
        let (encoder, decoder) = serde::generate_codecs(
            settings,
            serde_settings,
            None,
            |arena| serde::polyvariants_legacy_decoder(settings, &parsed, arena),
            &cases,
            arena,
        )?;
        let encoder = if serde_settings.legacy_write && settings.do_encode {
            let legacy: Vec<ParsedPolyvariantField> = parsed
                .iter()
                .map(|field| ParsedPolyvariantField {
                    alias: expr_constant(arena.string_constant(&field.name), arena),
                    has_attr_as: false,
                    ..field.clone()
                })
                .collect();
            Some(polyvars_generate_encoder(
                settings, false, false, &legacy, arena,
            )?)
        } else {
            encoder
        };
        return Ok((encoder, decoder));
    }
    for row in row_fields {
        if let RowField::Rtag(_, attrs, _, _) = row {
            serde::reject_flags(attrs, arena)?;
        }
    }
    let count_has_attr = parsed.iter().filter(|v| v.has_attr_as).count();
    let has_attr_as = if count_has_attr > 0 {
        if count_has_attr == parsed.len() {
            true
        } else {
            return Err("Partial @spice.as usage is not allowed".to_string());
        }
    } else {
        false
    };

    let encoder = if settings.do_encode {
        Some(polyvars_generate_encoder(
            settings,
            unboxed,
            has_attr_as,
            &parsed,
            arena,
        )?)
    } else {
        None
    };

    let decoder = if settings.do_decode {
        if unboxed {
            let first_row = row_fields
                .first()
                .ok_or_else(|| "Internal spice error: missing row field".to_string())?;
            polyvars_generate_unboxed_decode(settings, first_row, arena)?
        } else if has_attr_as {
            let mut string_cases = Vec::new();
            let mut number_cases = Vec::new();
            for row in &parsed {
                if let Some(pair) = polyvars_generate_decoder_case_attr(true, settings, row, arena)?
                {
                    string_cases.push(pair);
                }
                if let Some(pair) =
                    polyvars_generate_decoder_case_attr(false, settings, row, arena)?
                {
                    number_cases.push(pair);
                }
            }

            let spice_prefix = arena.spice_polyvars_str();
            let decoder_switch = build_ifthenelse_with_prefix(arena, string_cases, spice_prefix);
            let decoder_switch_num =
                build_ifthenelse_with_prefix(arena, number_cases, spice_prefix);

            let json_expr = expr_ident_path(arena, &["v"]);
            let match_expr = expr_match(
                expr_constraint(json_expr.clone(), ctyp_json_t(arena), arena),
                vec![
                    case(
                        pat_construct_with_loc(
                            lident_path_static(arena, &["JSON", "String"]),
                            Some(pat_var_dummy(arena, "str_or_num")),
                            arena.dummy_loc(),
                            arena,
                        ),
                        decoder_switch,
                        arena,
                    ),
                    case(
                        pat_construct_with_loc(
                            lident_path_static(arena, &["JSON", "Number"]),
                            Some(pat_var_dummy(arena, "str_or_num")),
                            arena.dummy_loc(),
                            arena,
                        ),
                        decoder_switch_num,
                        arena,
                    ),
                    case(
                        pat_any(arena),
                        {
                            let not_string = expr_constant_literal(arena, "Not a JSONString");
                            expr_spice_error_polyvars(arena, not_string, json_expr, None)
                        },
                        arena,
                    ),
                ],
                arena,
            );
            Some(expr_fun(
                ArgLabel::Nolabel,
                pat_var_dummy(arena, "v"),
                match_expr,
                Some(1),
                arena,
            ))
        } else {
            let mut cases = Vec::new();
            for row in row_fields {
                cases.push(polyvars_generate_decoder_case(settings, row, arena)?);
            }
            let json_arr_expr = expr_ident_path(arena, &["json_arr"]);
            let head_expr = expr_apply(
                expr_ident_path(arena, &["Array", "getUnsafe"]),
                vec![
                    (ArgLabel::Nolabel, json_arr_expr.clone()),
                    (
                        ArgLabel::Nolabel,
                        expr_constant(Constant::Integer(arena.intern_string("0"), None), arena),
                    ),
                ],
                false,
                arena.dummy_loc(),
                arena,
            );
            let default_case = case(
                pat_any(arena),
                {
                    let invalid_ctor =
                        expr_constant_literal(arena, "Invalid polymorphic variant constructor");
                    expr_spice_error_polyvars(arena, invalid_ctor, head_expr.clone(), None)
                },
                arena,
            );
            cases.push(default_case);

            let decoder_switch = expr_match(head_expr, cases, arena);

            let json_expr = expr_ident_path(arena, &["v"]);
            let match_expr = expr_match(
                expr_constraint(json_expr.clone(), ctyp_json_t(arena), arena),
                vec![
                    case(
                        pat_construct_with_loc(
                            lident_path_static(arena, &["JSON", "Array"]),
                            Some(pat_array(vec![], arena)),
                            arena.dummy_loc(),
                            arena,
                        ),
                        {
                            let empty_array = expr_constant_literal(
                                arena,
                                "Expected polyvariant, found empty array",
                            );
                            expr_spice_error_polyvars(arena, empty_array, json_expr.clone(), None)
                        },
                        arena,
                    ),
                    case(
                        pat_construct_with_loc(
                            lident_path_static(arena, &["JSON", "Array"]),
                            Some(pat_var_dummy(arena, "json_arr")),
                            arena.dummy_loc(),
                            arena,
                        ),
                        decoder_switch,
                        arena,
                    ),
                    case(
                        pat_any(arena),
                        {
                            let not_poly = expr_constant_literal(arena, "Not a polyvariant");
                            expr_spice_error_polyvars(arena, not_poly, json_expr, None)
                        },
                        arena,
                    ),
                ],
                arena,
            );
            Some(expr_fun(
                ArgLabel::Nolabel,
                pat_var_dummy(arena, "v"),
                match_expr,
                Some(1),
                arena,
            ))
        }
    } else {
        None
    };

    Ok((encoder, decoder))
}

/// Where the codecs of a type declaration are declared. The OCaml ppx-spice
/// names them with `mknoloc`, so reanalyze skipped them as ghost bindings and
/// never reported an unused codec; here they are named in the declaration.
/// reanalyze keys a declaration by its start and gives it the references made
/// from inside its range, so the two ranges are disjoint and start where no
/// other declaration does: the encoders (`t_encode` and `t_encodeJson`, one
/// declaration, so using either keeps both) span the type's name, and the
/// decoder is the empty range where the declaration starts, at `type`, or
/// at the attributes of an `and` declaration, before the name.
#[derive(Clone, Copy)]
struct CodecLocs {
    encoder: LocIdx,
    decoder: LocIdx,
}

impl CodecLocs {
    /// Cost: O(1); pushes one location.
    fn of(decl: &TypeDeclaration, arena: &mut ParseArena) -> CodecLocs {
        let declared = arena.get_location(decl.ptype_loc);
        CodecLocs {
            encoder: decl.ptype_name.loc,
            decoder: arena.push_loc(declared.loc_start, declared.loc_start, declared.loc_ghost),
        }
    }
}

fn unused_value_warning_attribute(arena: &mut ParseArena) -> Attribute {
    let warning = expr_constant_literal(arena, "-32");
    let item = StructureItem {
        pstr_desc: StructureItemDesc::Pstr_eval(Box::new((
            arena.push_expr(warning),
            Attributes::new(),
        ))),
        pstr_loc: arena.dummy_loc(),
    };
    (
        Located::new(arena.intern_string("warning"), arena.dummy_loc()),
        Payload::PStr(Box::new(vec![item])),
    )
}

fn generate_codec_decls(
    type_name: &str,
    locs: CodecLocs,
    param_names: &[String],
    mut value_encoder: Option<Expression>,
    codecs: (Option<Expression>, Option<Expression>),
    arena: &mut ParseArena,
) -> Vec<ValueBinding> {
    let count = usize::from(codecs.0.is_some()) * 2 + usize::from(codecs.1.is_some());
    let mut vbs = Vec::with_capacity(count);

    if let Some(encoder) = codecs.0 {
        let mut encoder = Some(encoder);
        for suffix in [ENCODER_FUNC_SUFFIX, VALUE_ENCODER_FUNC_SUFFIX] {
            let runtime_v_idx = arena.spice_runtime_v();
            let selected_encoder = if suffix == VALUE_ENCODER_FUNC_SUFFIX {
                value_encoder.take().unwrap_or_else(|| encoder.take().expect("encoder consumed once"))
            } else {
                encoder.as_ref().expect("encoder retained for value encoder").clone()
            };
            let applied = expr_apply(
                selected_encoder,
                vec![(ArgLabel::Nolabel, expr_ident_path(arena, &["v"]))],
                false,
                arena.dummy_loc(),
                arena,
            );
            let mut expr = expr_fun(
                ArgLabel::Nolabel,
                pat_var_idx(arena, runtime_v_idx, arena.dummy_loc()),
                applied,
                Some(1),
                arena,
            );
            for param in param_names.iter().rev() {
                let name = format!("{}{}", ENCODER_VAR_PREFIX, param);
                expr = expr_fun(
                    ArgLabel::Nolabel,
                    pat_var_dynamic(arena, &name, arena.none_loc()),
                    expr,
                    None,
                    arena,
                );
            }

            let name = format!("{}{}", type_name, suffix);
            vbs.push(codec_binding(&name, locs.encoder, expr, arena));
        }
    }

    if let Some(decoder) = codecs.1 {
        let runtime_v_idx = arena.spice_runtime_v();
        let mut expr = expr_fun(
            ArgLabel::Nolabel,
            pat_var_idx(arena, runtime_v_idx, arena.dummy_loc()),
            expr_apply(
                decoder,
                vec![(ArgLabel::Nolabel, expr_ident_path(arena, &["v"]))],
                false,
                arena.dummy_loc(),
                arena,
            ),
            Some(1),
            arena,
        );
        for param in param_names.iter().rev() {
            let name = format!("{}{}", DECODER_VAR_PREFIX, param);
            expr = expr_fun(
                ArgLabel::Nolabel,
                pat_var_dynamic(arena, &name, arena.none_loc()),
                expr,
                None,
                arena,
            );
        }

        let name = format!("{}{}", type_name, DECODER_FUNC_SUFFIX);
        vbs.push(codec_binding(&name, locs.decoder, expr, arena));
    }

    vbs
}

/// `let name = expr` at `loc`. A codec the module's interface hides would
/// now warn as an unused value (32), which the generated code never did:
/// every codec binding allows it, as the value encoder always has.
fn codec_binding(name: &str, loc: LocIdx, expr: Expression, arena: &mut ParseArena) -> ValueBinding {
    let name_idx = arena.push_string(name);
    let pat_loc = arena.clone_loc(loc);
    let pat = pat_var_idx_with_loc(arena, name_idx, pat_loc);
    let attributes = vec![unused_value_warning_attribute(arena)].into();
    ValueBinding {
        pvb_jsx_component: None,
        pvb_pat: arena.push_pat(pat),
        pvb_expr: arena.push_expr(expr),
        pvb_attributes: attributes,
        pvb_loc: arena.clone_loc(loc),
    }
}

/// utils.ml `get_default_option_inner_type`: the inner type of an
/// `option<t>` without `@spice.codec`.
fn default_option_inner_type(manifest: &CoreType, arena: &ParseArena) -> Option<CoreTypeIdx> {
    if !matches!(
        get_attribute_by_name(&manifest.ptyp_attributes, "spice.codec", arena),
        Ok(None)
    ) {
        return None;
    }
    let CoreTypeDesc::Ptyp_constr(inner) = &manifest.ptyp_desc else {
        return None;
    };
    let (constructor, args) = inner;
    (args.len() == 1 && longident_matches(arena, constructor.txt, &["option"]))
        .then(|| arena.type_list(*args)[0])
}

fn manifest_value_encoder(
    settings: GeneratorSettings,
    manifest: &CoreType,
    arena: &mut ParseArena,
) -> SpiceResult<Option<Expression>> {
    if get_attribute_by_name(&manifest.ptyp_attributes, "spice.codec", arena)?.is_some() {
        return Ok(None);
    }
    let CoreTypeDesc::Ptyp_constr(inner) = &manifest.ptyp_desc else {
        return Ok(None);
    };
    let (constructor, args) = inner;
    if !longident_matches(arena, constructor.txt, &["option"]) || args.len() != 1 {
        return Ok(None);
    }
    Ok(codecs_generate_value_codecs(settings, manifest, arena)?.0)
}

/// structure.ml `with_fallback`: with `@spice.fallback(value)`, whatever the
/// decoder rejects decodes to `value`; exceptions still propagate.
fn with_fallback(
    attributes: &[Attribute],
    codecs: (Option<Expression>, Option<Expression>),
    arena: &mut ParseArena,
) -> SpiceResult<(Option<Expression>, Option<Expression>)> {
    let Some(attribute) = get_attribute_by_name(attributes, "spice.fallback", arena)? else {
        return Ok(codecs);
    };
    let fallback = get_expression_from_payload(attribute, arena)?;
    let (encoder, decoder) = codecs;
    let Some(decoder) = decoder else {
        return Ok((encoder, None));
    };
    // fun v -> match decoder(v) with | Ok _ as ok -> ok | Error _ -> Ok(fallback)
    let v_idx = arena.spice_runtime_v();
    let v_loc = arena.dummy_loc();
    let v_expr = expr_ident_from_str_idx(arena, v_idx, v_loc);
    let decoded = expr_apply(
        decoder,
        vec![(ArgLabel::Nolabel, v_expr)],
        false,
        arena.dummy_loc(),
        arena,
    );
    let ok_lid = {
        let name = arena.intern_string("Ok");
        arena.push_lident_from_idx(name)
    };
    let ok_any = {
        let any = pat_any(arena);
        let loc = arena.dummy_loc();
        pat_construct_with_loc(ok_lid, Some(any), loc, arena)
    };
    let ok_name = arena.intern_string("ok");
    let ok_alias = Pattern {
        ppat_desc: PatternDesc::Ppat_alias(
            arena.push_pat(ok_any),
            Located::new(ok_name, arena.dummy_loc()),
        ),
        ppat_loc: arena.dummy_loc(),
        ppat_attributes: Attributes::new(),
    };
    let ok_expr = expr_ident_from_str_idx(arena, ok_name, arena.dummy_loc());
    let error_any = {
        let name = arena.intern_string("Error");
        let lid = arena.push_lident_from_idx(name);
        let any = pat_any(arena);
        let loc = arena.dummy_loc();
        pat_construct_with_loc(lid, Some(any), loc, arena)
    };
    let ok_fallback = {
        let name = arena.intern_string("Ok");
        let lid = arena.push_lident_from_idx(name);
        let loc = arena.dummy_loc();
        expr_construct_with_loc(lid, Some(fallback), loc, arena)
    };
    let cases = vec![
        case(ok_alias, ok_expr, arena),
        case(error_any, ok_fallback, arena),
    ];
    let body = expr_match(decoded, cases, arena);
    let v_pat = pat_var_idx(arena, v_idx, v_loc);
    Ok((
        encoder,
        Some(expr_fun(ArgLabel::Nolabel, v_pat, body, Some(1), arena)),
    ))
}

fn map_type_decl_structure(
    decl: &TypeDeclaration,
    generator_settings: Option<GeneratorSettings>,
    arena: &mut ParseArena,
) -> SpiceResult<Vec<ValueBinding>> {
    let type_name = arena.get_string(decl.ptype_name.txt).to_string();

    let is_unboxed = matches!(
        get_attribute_by_name(&decl.ptype_attributes, "unboxed", arena),
        Ok(Some(_))
    );

    let settings = match generator_settings {
        None => return Ok(vec![]),
        Some(v) => v,
    };

    let param_names = get_param_names(&decl.ptype_params, arena)?;
    let locs = CodecLocs::of(decl, arena);

    match (&decl.ptype_manifest, &decl.ptype_kind) {
        (None, TypeKind::Ptype_abstract) => {
            Err("Can't generate codecs for unspecified type".to_string())
        }
        (Some(manifest_idx), TypeKind::Ptype_abstract) => {
            let manifest = arena.get_core_type(*manifest_idx).clone();
            match &manifest.ptyp_desc {
                CoreTypeDesc::Ptyp_variant(inner) => {
                    let (ref row_fields, _, _) = **inner;
                    let codecs = polyvars_generate_codecs(settings, row_fields, is_unboxed, arena)?;
                    let codecs = with_fallback(&decl.ptype_attributes, codecs, arena)?;
                    Ok(generate_codec_decls(
                        &type_name,
                        locs,
                        &param_names,
                        None,
                        codecs,
                        arena,
                    ))
                }
                _ => {
                    let value_encoder = manifest_value_encoder(settings, &manifest, arena)?;
                    let codecs = codecs_generate_codecs(settings, &manifest, arena)?;
                    let codecs = with_fallback(&decl.ptype_attributes, codecs, arena)?;
                    Ok(generate_codec_decls(
                        &type_name,
                        locs,
                        &param_names,
                        value_encoder,
                        codecs,
                        arena,
                    ))
                }
            }
        }
        (Some(manifest_idx), _) => {
            let manifest = arena.get_core_type(*manifest_idx).clone();
            let value_encoder = manifest_value_encoder(settings, &manifest, arena)?;
            let codecs = codecs_generate_codecs(settings, &manifest, arena)?;
            let codecs = with_fallback(&decl.ptype_attributes, codecs, arena)?;
            Ok(generate_codec_decls(
                &type_name,
                locs,
                &param_names,
                value_encoder,
                codecs,
                arena,
            ))
        }
        (None, TypeKind::Ptype_variant(constructors)) => {
            let codecs = variants_generate_codecs(settings, constructors, is_unboxed, arena)?;
            let codecs = with_fallback(&decl.ptype_attributes, codecs, arena)?;
            Ok(generate_codec_decls(
                &type_name,
                locs,
                &param_names,
                None,
                codecs,
                arena,
            ))
        }
        (None, TypeKind::Ptype_record(labels)) => {
            let codecs = records_generate_codecs(settings, labels, is_unboxed, arena)?;
            let codecs = with_fallback(&decl.ptype_attributes, codecs, arena)?;
            Ok(generate_codec_decls(
                &type_name,
                locs,
                &param_names,
                None,
                codecs,
                arena,
            ))
        }
        _ => Err("This type is not handled by spice".to_string()),
    }
}

fn attribute_is_spice(attr: &Attribute, arena: &ParseArena) -> bool {
    let name = arena.get_string(attr.0.txt);
    name == ANNOTATION_NAME || name.starts_with("spice.")
}

fn type_declaration_has_spice_attr(decl: &TypeDeclaration, arena: &ParseArena) -> bool {
    decl.ptype_attributes
        .iter()
        .any(|attr| attribute_is_spice(attr, arena))
}

fn module_type_contains_spice_type_decl(mod_type: &ModuleType, arena: &ParseArena) -> bool {
    match &mod_type.pmty_desc {
        ModuleTypeDesc::Pmty_signature(items) => items
            .iter()
            .any(|item| signature_item_contains_spice_type_decl(item, arena)),
        ModuleTypeDesc::Pmty_functor(inner) => {
            let (_, arg, body) = &**inner;
            arg.map(|arg_idx| {
                let arg_type = arena.get_mod_type(arg_idx);
                module_type_contains_spice_type_decl(arg_type, arena)
            })
            .unwrap_or(false)
                || module_type_contains_spice_type_decl(arena.get_mod_type(*body), arena)
        }
        ModuleTypeDesc::Pmty_with(inner) => {
            let (base, constraints) = &**inner;
            module_type_contains_spice_type_decl(arena.get_mod_type(*base), arena)
                || constraints.iter().any(|constraint| match constraint {
                    WithConstraint::Pwith_type(_, decl)
                    | WithConstraint::Pwith_typesubst(_, decl) => {
                        type_declaration_has_spice_attr(decl, arena)
                    }
                    WithConstraint::Pwith_module(_, _) | WithConstraint::Pwith_modsubst(_, _) => {
                        false
                    }
                })
        }
        ModuleTypeDesc::Pmty_typeof(expr_idx) => {
            module_expr_contains_spice_type_decl(arena.get_mod_expr(*expr_idx), arena)
        }
        ModuleTypeDesc::Pmty_ident(_)
        | ModuleTypeDesc::Pmty_alias(_)
        | ModuleTypeDesc::Pmty_extension(_) => false,
    }
}

fn module_expr_contains_spice_type_decl(mod_expr: &ModuleExpr, arena: &ParseArena) -> bool {
    match &mod_expr.pmod_desc {
        ModuleExprDesc::Pmod_structure(items) => items
            .iter()
            .any(|item| structure_item_contains_spice_type_decl(item, arena)),
        ModuleExprDesc::Pmod_functor(inner) => {
            let (_, arg, body) = &**inner;
            arg.map(|arg_idx| {
                let arg_type = arena.get_mod_type(arg_idx);
                module_type_contains_spice_type_decl(arg_type, arena)
            })
            .unwrap_or(false)
                || module_expr_contains_spice_type_decl(arena.get_mod_expr(*body), arena)
        }
        ModuleExprDesc::Pmod_apply(lhs, rhs) => {
            module_expr_contains_spice_type_decl(arena.get_mod_expr(*lhs), arena)
                || module_expr_contains_spice_type_decl(arena.get_mod_expr(*rhs), arena)
        }
        ModuleExprDesc::Pmod_constraint(lhs, mty) => {
            module_expr_contains_spice_type_decl(arena.get_mod_expr(*lhs), arena)
                || module_type_contains_spice_type_decl(arena.get_mod_type(*mty), arena)
        }
        ModuleExprDesc::Pmod_await(inner) => {
            module_expr_contains_spice_type_decl(arena.get_mod_expr(*inner), arena)
        }
        ModuleExprDesc::Pmod_ident(_)
        | ModuleExprDesc::Pmod_unpack(_)
        | ModuleExprDesc::Pmod_extension(_) => false,
    }
}

fn signature_item_contains_spice_type_decl(item: &SignatureItem, arena: &ParseArena) -> bool {
    match &item.psig_desc {
        SignatureItemDesc::Psig_type(inner) => {
            let (_, decls) = &**inner;
            decls
                .iter()
                .any(|decl| type_declaration_has_spice_attr(decl, arena))
        }
        SignatureItemDesc::Psig_module(md) => {
            module_type_contains_spice_type_decl(arena.get_mod_type(md.pmd_type), arena)
        }
        SignatureItemDesc::Psig_recmodule(mds) => mds
            .iter()
            .any(|md| module_type_contains_spice_type_decl(arena.get_mod_type(md.pmd_type), arena)),
        SignatureItemDesc::Psig_modtype(mtd) => mtd
            .pmtd_type
            .map(|mod_type| {
                module_type_contains_spice_type_decl(arena.get_mod_type(mod_type), arena)
            })
            .unwrap_or(false),
        SignatureItemDesc::Psig_include(incl) => {
            module_type_contains_spice_type_decl(arena.get_mod_type(incl.pincl_mod), arena)
        }
        SignatureItemDesc::Psig_value(_)
        | SignatureItemDesc::Psig_typext(_)
        | SignatureItemDesc::Psig_exception(_)
        | SignatureItemDesc::Psig_open(_)
        | SignatureItemDesc::Psig_attribute(_)
        | SignatureItemDesc::Psig_extension(_) => false,
    }
}

fn structure_item_contains_spice_type_decl(item: &StructureItem, arena: &ParseArena) -> bool {
    #[cfg(test)]
    {
        let mut steps = arena.derived_scope_steps.get();
        steps.presence_items += 1;
        arena.derived_scope_steps.set(steps);
    }
    match &item.pstr_desc {
        StructureItemDesc::Pstr_type(inner) => {
            let (_, decls) = &**inner;
            decls
                .iter()
                .any(|decl| type_declaration_has_spice_attr(decl, arena))
        }
        StructureItemDesc::Pstr_module(mb) => {
            module_expr_contains_spice_type_decl(arena.get_mod_expr(mb.pmb_expr), arena)
        }
        StructureItemDesc::Pstr_recmodule(mbs) => mbs
            .iter()
            .any(|mb| module_expr_contains_spice_type_decl(arena.get_mod_expr(mb.pmb_expr), arena)),
        StructureItemDesc::Pstr_modtype(mtd) => mtd
            .pmtd_type
            .map(|mod_type| {
                module_type_contains_spice_type_decl(arena.get_mod_type(mod_type), arena)
            })
            .unwrap_or(false),
        StructureItemDesc::Pstr_include(incl) => {
            module_expr_contains_spice_type_decl(arena.get_mod_expr(incl.pincl_mod), arena)
        }
        StructureItemDesc::Pstr_eval(_)
        | StructureItemDesc::Pstr_value(_)
        | StructureItemDesc::Pstr_derived(_)
        | StructureItemDesc::Pstr_primitive(_)
        | StructureItemDesc::Pstr_typext(_)
        | StructureItemDesc::Pstr_exception(_)
        | StructureItemDesc::Pstr_open(_)
        | StructureItemDesc::Pstr_attribute(_)
        | StructureItemDesc::Pstr_extension(_)
        | StructureItemDesc::Pstr_raw(_) => false,
    }
}

struct LocCloner<'a, 'scope> {
    arena: &'a mut ParseArena,
    error: Option<String>,
    scope: super::derive::Scope<'scope>,
}

impl<'a, 'scope> LocCloner<'a, 'scope> {
    fn new(arena: &'a mut ParseArena, scope: super::derive::Scope<'scope>) -> Self {
        Self { arena, error: None, scope }
    }

    fn finish(self) -> SpiceResult<()> {
        match self.error {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }

    fn expression_idx(&mut self, idx: &mut ExprIdx) {
        let mut expr = self.arena.get_expr(*idx).clone();
        self.expression(&mut expr);
        *idx = self.arena.push_expr(expr);
    }

    fn pattern_idx(&mut self, idx: &mut PatIdx) {
        let mut pat = self.arena.get_pat(*idx).clone();
        self.pattern(&mut pat);
        *idx = self.arena.push_pat(pat);
    }

    fn core_type_idx(&mut self, idx: &mut CoreTypeIdx) {
        let mut typ = self.arena.get_core_type(*idx).clone();
        self.core_type(&mut typ);
        *idx = self.arena.push_core_type(typ);
    }

    fn mod_expr_idx(&mut self, idx: &mut ModExprIdx) {
        let mut me = self.arena.get_mod_expr(*idx).clone();
        self.module_expr(&mut me);
        *idx = self.arena.push_mod_expr(me);
    }

    fn mod_type_idx(&mut self, idx: &mut ModTypeIdx) {
        let mut mt = self.arena.get_mod_type(*idx).clone();
        self.module_type(&mut mt);
        *idx = self.arena.push_mod_type(mt);
    }

    fn loc(&mut self, loc: &mut LocIdx) {
        if loc.is_none() || *loc == self.arena.dummy_loc() {
            return;
        }
        *loc = self.arena.clone_loc(*loc);
    }

    fn pos(&mut self, pos: &mut PosIdx) {
        if *pos == self.arena.none_pos() {
            return;
        }
        let position = *self.arena.get_position(*pos);
        *pos = self.arena.push_position(position);
    }

    fn raw_source(&mut self, source: &mut crate::parser::ast::RawSource) {
        match source {
            crate::parser::ast::RawSource::String(s)
            | crate::parser::ast::RawSource::Template(s) => self.located(s),
        }
    }

    fn located<T>(&mut self, loc: &mut Located<T>) {
        self.loc(&mut loc.loc);
    }

    fn arg_label(&mut self, label: &mut ArgLabel) {
        match label {
            ArgLabel::Labelled(loc) | ArgLabel::Optional(loc) => {
                // External spice PPX path does not preserve argument-label locations.
                // Keep labels but normalize their location to none.
                loc.loc = self.arena.none_loc();
            }
            ArgLabel::Nolabel => {}
        }
    }

    fn attributes(&mut self, attrs: &mut Attributes) {
        for attr in attrs {
            self.attribute(attr);
        }
    }

    fn attribute(&mut self, attr: &mut Attribute) {
        self.located(&mut attr.0);
        self.payload(&mut attr.1);
    }

    fn remove_res_async_attr(&mut self, attrs: &mut Attributes) {
        if !attrs
            .iter()
            .any(|attr| self.arena.get_string(attr.0.txt) == "res.async")
        {
            return;
        }
        *attrs = attrs
            .iter()
            .filter(|attr| self.arena.get_string(attr.0.txt) != "res.async")
            .cloned()
            .collect::<Vec<_>>()
            .into();
    }

    fn normalize_jsx_fragment_expr_loc(&mut self, expr: &mut Expression) {
        let (opening, closing) = match &expr.pexp_desc {
            ExpressionDesc::Pexp_jsx_element(jsx) => match jsx.as_ref() {
                JsxElement::Fragment(frag) => (frag.opening, frag.closing),
                _ => return,
            },
            _ => return,
        };
        if opening == self.arena.none_pos() || closing == self.arena.none_pos() {
            return;
        }

        let start = *self.arena.get_position(opening);
        let end = *self.arena.get_position(closing);
        if start.cnum < start.bol || end.cnum < end.bol {
            return;
        }

        // External spice PPX mapper keeps fragment loc from opening to closing
        // fragment positions.
        let start_idx = self.arena.push_position(start);
        let end_idx = self.arena.push_position(end);
        let ghost = self.arena.get_location(expr.pexp_loc).loc_ghost;
        expr.pexp_loc = self.arena.push_loc(start_idx, end_idx, ghost);
    }

    fn extension(&mut self, ext: &mut Extension) {
        self.located(&mut ext.0);
        self.payload(&mut ext.1);
    }

    fn payload(&mut self, payload: &mut Payload) {
        match payload {
            Payload::PStr(items) => {
                for item in items.iter_mut() {
                    self.structure_item(item);
                }
            }
            Payload::PSig(items) => {
                for item in items.iter_mut() {
                    self.signature_item(item);
                }
            }
            Payload::PTyp(typ) => self.core_type_idx(typ),
            Payload::PPat(inner) => {
                let (ref mut pat, ref mut guard) = **inner;
                self.pattern_idx(pat);
                if let Some(expr) = guard {
                    self.expression_idx(expr);
                }
            }
        }
    }

    fn core_type(&mut self, typ: &mut CoreType) {
        self.loc(&mut typ.ptyp_loc);
        self.attributes(&mut typ.ptyp_attributes);
        self.core_type_desc(&mut typ.ptyp_desc);
    }

    fn type_arg(&mut self, arg: &mut TypeArg) {
        self.attributes(&mut arg.attrs);
        self.arg_label(&mut arg.lbl);
        self.core_type_idx(&mut arg.typ);
    }

    fn package_type(&mut self, pkg: &mut PackageType) {
        self.located(&mut pkg.0);
        for (lid, typ) in pkg.1.iter_mut() {
            self.located(lid);
            self.core_type_idx(typ);
        }
    }

    fn row_field(&mut self, row: &mut RowField) {
        match row {
            RowField::Rtag(label, attrs, _, types) => {
                self.located(label);
                self.attributes(attrs);
                for group in types {
                    self.located(group);
                    for typ in group.txt.iter_mut() {
                        self.core_type_idx(typ);
                    }
                }
            }
            RowField::Rinherit(typ) => self.core_type_idx(typ),
        }
    }

    fn object_field(&mut self, field: &mut ObjectField) {
        match field {
            ObjectField::Otag(name, attrs, typ) => {
                self.located(name);
                self.attributes(attrs);
                self.core_type_idx(typ);
            }
            ObjectField::Oinherit(typ) => self.core_type_idx(typ),
        }
    }

    fn core_type_desc(&mut self, desc: &mut CoreTypeDesc) {
        match desc {
            CoreTypeDesc::Ptyp_any | CoreTypeDesc::Ptyp_var(_) => {}
            CoreTypeDesc::Ptyp_arrow(inner) => {
                let (ref mut arg, ref mut ret, arity) = **inner;
                let mut args = self.arena.nary_arrow_args(arg, arity).into_owned();
                for arg in &mut args {
                    self.type_arg(arg);
                }
                self.core_type_idx(ret);
                if args.len() > 1 {
                    self.arena.set_nary_arrow_args(arity, args.clone());
                }
                **arg = args.remove(0);
            }
            CoreTypeDesc::Ptyp_tuple(types) => {
                let mut new_types = self.arena.type_list(*types).to_vec();
                for typ in new_types.iter_mut() {
                    self.core_type_idx(typ);
                }
                *types = self.arena.push_type_list(&new_types);
            }
            CoreTypeDesc::Ptyp_constr(inner) => {
                let (ref mut lid, ref mut args) = *inner;
                self.located(lid);
                // The copy gets its own list; the original keeps its own.
                let mut new_args = self.arena.type_list(*args).to_vec();
                for typ in new_args.iter_mut() {
                    self.core_type_idx(typ);
                }
                *args = self.arena.push_type_list(&new_args);
            }
            CoreTypeDesc::Ptyp_object(inner) => {
                let (ref mut fields, _) = **inner;
                for field in fields.iter_mut() {
                    self.object_field(field);
                }
            }
            CoreTypeDesc::Ptyp_alias(inner) => {
                let (ref mut typ, _) = **inner;
                self.core_type_idx(typ);
            }
            CoreTypeDesc::Ptyp_variant(inner) => {
                let (ref mut rows, _, ref labels) = **inner;
                for row in rows.iter_mut() {
                    self.row_field(row);
                }
                if let Some(labels) = labels {
                    let _ = labels;
                }
            }
            CoreTypeDesc::Ptyp_poly(inner) => {
                let (ref mut vars, ref mut typ) = **inner;
                for var in vars.iter_mut() {
                    self.located(var);
                }
                self.core_type_idx(typ);
            }
            CoreTypeDesc::Ptyp_package(pkg) => self.package_type(pkg),
            CoreTypeDesc::Ptyp_extension(ext) => self.extension(ext),
        }
    }

    fn pattern_record_field(&mut self, field: &mut PatternRecordField) {
        self.located(&mut field.lid);
        self.pattern_idx(&mut field.pat);
    }

    fn pattern(&mut self, pat: &mut Pattern) {
        self.loc(&mut pat.ppat_loc);
        self.attributes(&mut pat.ppat_attributes);
        self.pattern_desc(&mut pat.ppat_desc);
    }

    fn pattern_desc(&mut self, desc: &mut PatternDesc) {
        match desc {
            PatternDesc::Ppat_any
            | PatternDesc::Ppat_constant(_)
            | PatternDesc::Ppat_interval(_) => {}
            PatternDesc::Ppat_var(name) => self.located(name),
            PatternDesc::Ppat_alias(pat, name) => {
                self.pattern_idx(pat);
                self.located(name);
            }
            PatternDesc::Ppat_tuple(items) | PatternDesc::Ppat_array(items) => {
                // The copy gets its own list; the original keeps its own.
                let mut new_items = self.arena.pat_list(*items).to_vec();
                for item in new_items.iter_mut() {
                    self.pattern_idx(item);
                }
                *items = self.arena.push_pat_list(&new_items);
            }
            PatternDesc::Ppat_dict(entries) => {
                for entry in entries.iter_mut() {
                    self.located(&mut entry.pdp_key);
                    self.pattern_idx(&mut entry.pdp_pattern);
                }
            }
            PatternDesc::Ppat_construct(lid, args) => {
                self.located(lid);
                self.located(&mut *args);
                let mut new_args = self.arena.pat_list(args.txt).to_vec();
                for arg in new_args.iter_mut() {
                    self.pattern_idx(arg);
                }
                args.txt = self.arena.push_pat_list(&new_args);
            }
            PatternDesc::Ppat_variant(inner) => {
                let (_, ref mut args) = **inner;
                self.located(args);
                // The rewritten node gets its own list; the original keeps its own.
                let mut new_items = self.arena.pat_list(args.txt).to_vec();
                for arg in new_items.iter_mut() {
                    self.pattern_idx(arg);
                }
                args.txt = self.arena.push_pat_list(&new_items);
            }
            PatternDesc::Ppat_record(inner) => {
                let (ref mut fields, _, ref mut record_rest) = **inner;
                // The rewritten node gets its own list; the original keeps its own.
                let mut new_fields = self.arena.pat_field_list(*fields).to_vec();
                for field in new_fields.iter_mut() {
                    self.pattern_record_field(field);
                }
                *fields = self.arena.push_pat_field_list(&new_fields);
                if let Some(rest) = record_rest {
                    self.loc(&mut rest.rest_loc);
                    self.located(&mut rest.rest_name);
                    if let Some(typ) = &mut rest.rest_type {
                        self.core_type_idx(typ);
                    }
                }
            }
            PatternDesc::Ppat_or(lhs, rhs) => {
                self.pattern_idx(lhs);
                self.pattern_idx(rhs);
            }
            PatternDesc::Ppat_constraint(inner) => {
                let (ref mut pat, ref mut typ) = **inner;
                self.pattern_idx(pat);
                self.core_type_idx(typ);
            }
            PatternDesc::Ppat_type(lid) | PatternDesc::Ppat_variant_spread(lid) => {
                self.located(lid)
            }
            PatternDesc::Ppat_unpack(name) => self.located(name),
            PatternDesc::Ppat_exception(pat) => self.pattern_idx(pat),
            PatternDesc::Ppat_extension(ext) => self.extension(ext),
        }
    }

    fn expression_record_field(&mut self, field: &mut ExpressionRecordField) {
        self.located(&mut field.lid);
        self.expression_idx(&mut field.expr);
    }

    fn case(&mut self, case: &mut Case) {
        // External spice PPX path drops bar positions in mapped cases.
        case.pc_bar = None;
        self.pattern_idx(&mut case.pc_lhs);
        if let Some(expr) = &mut case.pc_guard {
            self.expression_idx(expr);
        }
        self.expression_idx(&mut case.pc_rhs);
    }

    fn value_binding(&mut self, vb: &mut ValueBinding) {
        let value_constraint = self.arena.value_constraint(vb.pvb_pat).cloned();
        self.pattern_idx(&mut vb.pvb_pat);
        self.expression_idx(&mut vb.pvb_expr);
        self.attributes(&mut vb.pvb_attributes);
        self.loc(&mut vb.pvb_loc);
        if let Some(mut constraint) = value_constraint {
            for newtype in &mut constraint.pvc_newtypes {
                self.located(newtype);
            }
            self.core_type_idx(&mut constraint.pvc_type);
            self.arena
                .set_value_constraint(vb.pvb_pat, constraint, vb.pvb_expr, vb.pvb_loc);
        }
    }

    fn value_description(&mut self, vd: &mut ValueDescription) {
        self.located(&mut vd.pval_name);
        self.core_type_idx(&mut vd.pval_type);
        self.attributes(&mut vd.pval_attributes);
        self.loc(&mut vd.pval_loc);
    }

    fn jsx_element(&mut self, element: &mut JsxElement) {
        if let JsxElement::Unary(unary) = element {
            // External spice PPX path normalizes unary JSX nodes into container
            // nodes with empty children.
            let props = std::mem::take(&mut unary.props);
            let mut container = JsxContainerElement {
                tag_name_start: unary.tag_name.clone(),
                opening_end: self.arena.none_pos(),
                props,
                children: vec![],
                closing_tag: None,
            };
            self.jsx_container_element(&mut container);
            *element = JsxElement::Container(container);
            return;
        }
        match element {
            JsxElement::Fragment(fragment) => self.jsx_fragment(fragment),
            JsxElement::Container(container) => self.jsx_container_element(container),
            JsxElement::Unary(_) => {}
        }
    }

    fn jsx_fragment(&mut self, fragment: &mut JsxFragment) {
        self.pos(&mut fragment.opening);
        for child in fragment.children.iter_mut() {
            self.expression_idx(child);
        }
        self.pos(&mut fragment.closing);
    }

    fn jsx_container_element(&mut self, element: &mut JsxContainerElement) {
        self.located(&mut element.tag_name_start);
        self.pos(&mut element.opening_end);
        for prop in element.props.iter_mut() {
            self.jsx_prop(prop);
        }
        for child in element.children.iter_mut() {
            self.expression_idx(child);
        }
        if let Some(tag) = &mut element.closing_tag {
            self.jsx_closing_tag(tag);
        }
    }

    fn jsx_closing_tag(&mut self, tag: &mut JsxClosingTag) {
        self.pos(&mut tag.start);
        self.located(&mut tag.name);
        self.pos(&mut tag.end);
    }

    fn jsx_prop(&mut self, prop: &mut JsxProp) {
        match prop {
            JsxProp::Punning { name, .. } => self.located(name),
            JsxProp::Value { name, value, .. } => {
                self.located(name);
                self.expression_idx(value);
            }
            JsxProp::Spreading { loc, expr } => {
                self.loc(loc);
                self.expression_idx(expr);
            }
        }
    }

    fn expression(&mut self, expr: &mut Expression) {
        self.loc(&mut expr.pexp_loc);
        self.attributes(&mut expr.pexp_attributes);
        self.expression_desc(&mut expr.pexp_desc);
        self.normalize_jsx_fragment_expr_loc(expr);
        let is_async_fun = matches!(
            &expr.pexp_desc,
            ExpressionDesc::Pexp_fun(inner) if inner.is_async
        );
        if is_async_fun {
            self.remove_res_async_attr(&mut expr.pexp_attributes);
        }
    }

    fn expression_desc(&mut self, desc: &mut ExpressionDesc) {
        match desc {
            ExpressionDesc::Pexp_ident(lid) => self.located(lid),
            ExpressionDesc::Pexp_constant(_) => {}
            ExpressionDesc::Pexp_break | ExpressionDesc::Pexp_continue => {}
            ExpressionDesc::Pexp_template(template) => {
                for segment in &mut template.source_segments {
                    self.located(segment);
                }
                for value in &mut template.values {
                    self.expression_idx(value);
                }
            }
            ExpressionDesc::Pexp_tagged_template(template) => {
                self.expression_idx(&mut template.tag);
                for segment in &mut template.raw_sources {
                    self.located(segment);
                }
                for value in &mut template.values {
                    self.expression_idx(value);
                }
            }
            ExpressionDesc::Pexp_let(inner) => {
                let (_, ref mut bindings, ref mut body) = *inner;
                let mut new_bindings = self.arena.vb_list(*bindings).to_vec();
                for binding in new_bindings.iter_mut() {
                    self.value_binding(binding);
                }
                *bindings = self.arena.push_vb_list(&new_bindings);
                self.expression_idx(body);
            }
            ExpressionDesc::Pexp_fun(inner) => {
                let mut params = self.arena.nary_fun_params(inner).into_owned();
                let mut newtypes = self.arena.nary_fun_newtypes(inner).to_vec();
                let unknown_arity = self.arena.nary_fun_unknown_arity(inner);
                for (newtype, attrs) in &mut newtypes {
                    self.located(newtype);
                    self.attributes(attrs);
                }
                for param in &mut params {
                    self.attributes(&mut param.p_attrs);
                    self.arg_label(&mut param.p_lbl);
                    if let Some(default) = &mut param.p_default {
                        self.expression_idx(default);
                    }
                    self.pattern_idx(&mut param.p_pat);
                }
                self.expression_idx(&mut inner.rhs);
                let first = params
                    .first()
                    .expect("Pexp_fun must contain at least one parameter")
                    .clone();
                inner.arg_label = first.p_lbl;
                inner.default = first.p_default;
                inner.lhs = first.p_pat;
                if params.len() > 1 {
                    self.arena
                        .set_nary_fun_params(inner.arity, params, unknown_arity);
                }
                if !newtypes.is_empty() {
                    self.arena.set_nary_fun_newtypes(inner.lhs, newtypes);
                }
            }
            ExpressionDesc::Pexp_apply(inner) => {
                let PexpApply { funct, args, .. } = inner;
                self.expression_idx(funct);
                // The copy gets its own argument list; the original keeps its own.
                let mut new_args = self.arena.apply_args(*args).to_vec();
                for (label, arg) in new_args.iter_mut() {
                    self.arg_label(label);
                    self.expression_idx(arg);
                }
                *args = self.arena.push_apply_args(&new_args);
            }
            ExpressionDesc::Pexp_match((expr, cases)) => {
                self.expression_idx(expr);
                let mut new_cases = self.arena.case_list(*cases).to_vec();
                for case in new_cases.iter_mut() {
                    self.case(case);
                }
                *cases = self.arena.push_case_list(&new_cases);
            }
            ExpressionDesc::Pexp_try((expr, cases, finally)) => {
                self.expression_idx(expr);
                let mut new_cases = self.arena.case_list(*cases).to_vec();
                for case in new_cases.iter_mut() {
                    self.case(case);
                }
                *cases = self.arena.push_case_list(&new_cases);
                if let Some(finally) = finally {
                    self.expression_idx(finally);
                }
            }
            ExpressionDesc::Pexp_tuple(items) | ExpressionDesc::Pexp_array(items) => {
                // The copy gets its own list; the original keeps its own.
                let mut new_items = self.arena.expr_list(*items).to_vec();
                for item in new_items.iter_mut() {
                    self.expression_idx(item);
                }
                *items = self.arena.push_expr_list(&new_items);
            }
            ExpressionDesc::Pexp_dict(entries) => {
                for entry in entries.iter_mut() {
                    match entry {
                        crate::parser::ast::DictEntry::Pdict_entry(key, e) => {
                            self.located(key);
                            self.expression_idx(e);
                        }
                        crate::parser::ast::DictEntry::Pdict_spread(e) => self.expression_idx(e),
                    }
                }
            }
            ExpressionDesc::Pexp_spread(_, elements) => {
                let mut new_elements = self.arena.spread_element_list(*elements).to_vec();
                for element in new_elements.iter_mut() {
                    match element {
                        crate::parser::ast::SpreadElement::Pspread_item(e)
                        | crate::parser::ast::SpreadElement::Pspread(e) => self.expression_idx(e),
                    }
                }
                *elements = self.arena.push_spread_element_list(&new_elements);
            }
            ExpressionDesc::Pexp_construct(lid, args) => {
                self.located(lid);
                self.located(&mut *args);
                let mut new_args = self.arena.expr_list(args.txt).to_vec();
                for expr in new_args.iter_mut() {
                    self.expression_idx(expr);
                }
                args.txt = self.arena.push_expr_list(&new_args);
            }
            ExpressionDesc::Pexp_variant(inner) => {
                let (_, ref mut args) = **inner;
                self.located(args);
                // The rewritten node gets its own list; the original keeps its own.
                let mut new_items = self.arena.expr_list(args.txt).to_vec();
                for expr in new_items.iter_mut() {
                    self.expression_idx(expr);
                }
                args.txt = self.arena.push_expr_list(&new_items);
            }
            ExpressionDesc::Pexp_record(inner) => {
                let (ref mut fields, ref mut base) = *inner;
                let mut new_fields = self.arena.expr_field_list(*fields).to_vec();
                for field in new_fields.iter_mut() {
                    self.expression_record_field(field);
                }
                *fields = self.arena.push_expr_field_list(&new_fields);
                if let Some(expr) = base {
                    self.expression_idx(expr);
                }
            }
            ExpressionDesc::Pexp_field(expr, lid) => {
                self.expression_idx(expr);
                self.located(lid);
            }
            ExpressionDesc::Pexp_setfield(inner) => {
                let (ref mut expr, ref mut lid, ref mut rhs) = **inner;
                self.expression_idx(expr);
                self.located(lid);
                self.expression_idx(rhs);
            }
            ExpressionDesc::Pexp_ifthenelse(inner) => {
                let (ref mut cond, ref mut then_expr, ref mut else_expr) = **inner;
                self.expression_idx(cond);
                self.expression_idx(then_expr);
                if let Some(expr) = else_expr {
                    self.expression_idx(expr);
                }
            }
            ExpressionDesc::Pexp_ternary(inner) => {
                let (ref mut cond, ref mut consequent, ref mut alternate) = **inner;
                self.expression_idx(cond);
                self.expression_idx(consequent);
                self.expression_idx(alternate);
            }
            ExpressionDesc::Pexp_braces(braces) => {
                self.loc(&mut braces.braces_loc);
                self.expression_idx(&mut braces.expr);
            }
            ExpressionDesc::Pexp_regexp(_) => {}
            ExpressionDesc::Pexp_sequence(first, second)
            | ExpressionDesc::Pexp_while(first, second) => {
                self.expression_idx(first);
                self.expression_idx(second);
            }
            ExpressionDesc::Pexp_for(inner) => {
                let (ref mut pat, ref mut start, ref mut end, _, ref mut body) = **inner;
                self.pattern_idx(pat);
                self.expression_idx(start);
                self.expression_idx(end);
                self.expression_idx(body);
            }
            ExpressionDesc::Pexp_for_of(inner) | ExpressionDesc::Pexp_for_await_of(inner) => {
                let (ref mut pat, ref mut iterable, ref mut body) = **inner;
                self.pattern_idx(pat);
                self.expression_idx(iterable);
                self.expression_idx(body);
            }
            ExpressionDesc::Pexp_constraint(inner) => {
                let (ref mut expr, ref mut typ) = **inner;
                self.expression_idx(expr);
                self.core_type_idx(typ);
            }
            ExpressionDesc::Pexp_coerce(inner) => {
                let (ref mut expr, ref mut from, ref mut to) = **inner;
                self.expression_idx(expr);
                if let Some(from) = from {
                    self.core_type_idx(from);
                }
                self.core_type_idx(to);
            }
            ExpressionDesc::Pexp_object_get(inner) => {
                let (ref mut expr, ref mut method) = **inner;
                self.expression_idx(expr);
                self.located(method);
            }
            ExpressionDesc::Pexp_object_set(inner) => {
                let (ref mut expr, ref mut name, ref mut value) = **inner;
                self.expression_idx(expr);
                self.located(name);
                self.expression_idx(value);
            }
            ExpressionDesc::Pexp_object_literal(fields) => {
                for (name, expr) in fields.iter_mut() {
                    self.located(name);
                    self.expression_idx(expr);
                }
            }
            ExpressionDesc::Pexp_letmodule(inner) => {
                let (ref mut name, ref mut module_expr, ref mut body) = **inner;
                self.located(name);
                self.mod_expr_idx(module_expr);
                self.expression_idx(body);
            }
            ExpressionDesc::Pexp_letexception(inner) => {
                let (ref mut ext, ref mut body) = **inner;
                self.extension_constructor(ext);
                self.expression_idx(body);
            }
            ExpressionDesc::Pexp_assert(expr) => self.expression_idx(expr),
            ExpressionDesc::Pexp_newtype(inner) => {
                let (ref mut name, ref mut expr) = **inner;
                self.located(name);
                self.expression_idx(expr);
            }
            ExpressionDesc::Pexp_pack(module_expr) => self.mod_expr_idx(module_expr),
            ExpressionDesc::Pexp_open(inner) => {
                let (_, ref mut lid, ref mut expr) = **inner;
                self.located(lid);
                let enclosing = self.scope;
                self.scope = enclosing.after_open();
                self.expression_idx(expr);
                self.scope = enclosing;
            }
            ExpressionDesc::Pexp_extension(ext) => self.extension(ext),
            ExpressionDesc::Pexp_raw(raw) => {
                self.loc(&mut raw.name_loc);
                self.raw_source(&mut raw.source);
            }
            // ast_mapper.ml `Pexp_todo`: `name_loc`, then the message.
            ExpressionDesc::Pexp_todo(todo) => {
                self.loc(&mut todo.name_loc);
                if let Some(message) = &mut todo.message {
                    self.expression_idx(message);
                }
            }
            ExpressionDesc::Pexp_await(expr) => self.expression_idx(expr),
            ExpressionDesc::Pexp_jsx_element(element) => self.jsx_element(element),
        }
    }

    fn module_expr(&mut self, module_expr: &mut ModuleExpr) {
        self.loc(&mut module_expr.pmod_loc);
        self.attributes(&mut module_expr.pmod_attributes);
        self.module_expr_desc(&mut module_expr.pmod_desc);
    }

    fn module_expr_desc(&mut self, desc: &mut ModuleExprDesc) {
        match desc {
            ModuleExprDesc::Pmod_ident(lid) => self.located(lid),
            ModuleExprDesc::Pmod_structure(items) => {
                let original = std::mem::take(items);
                match map_structure_items_with_mapper(&original, self.arena, true, self.scope) {
                    Ok(mapped) => **items = mapped,
                    Err(error) => {
                        *items = original;
                        self.error = Some(error);
                    }
                }
            }
            ModuleExprDesc::Pmod_functor(inner) => {
                let (ref mut name, ref mut mty, ref mut body) = **inner;
                self.located(name);
                if let Some(mty) = mty {
                    self.mod_type_idx(mty);
                }
                self.mod_expr_idx(body);
            }
            ModuleExprDesc::Pmod_apply(lhs, rhs) => {
                self.mod_expr_idx(lhs);
                self.mod_expr_idx(rhs);
            }
            ModuleExprDesc::Pmod_constraint(expr, mty) => {
                self.mod_expr_idx(expr);
                self.mod_type_idx(mty);
            }
            ModuleExprDesc::Pmod_unpack(expr) => self.expression_idx(expr),
            ModuleExprDesc::Pmod_extension(ext) => self.extension(ext),
            ModuleExprDesc::Pmod_await(inner) => self.mod_expr_idx(inner),
        }
    }

    fn module_type(&mut self, module_type: &mut ModuleType) {
        self.loc(&mut module_type.pmty_loc);
        self.attributes(&mut module_type.pmty_attributes);
        self.module_type_desc(&mut module_type.pmty_desc);
    }

    fn with_constraint(&mut self, constraint: &mut WithConstraint) {
        match constraint {
            WithConstraint::Pwith_type(lid, decl) | WithConstraint::Pwith_typesubst(lid, decl) => {
                self.located(lid);
                self.type_declaration(decl);
            }
            WithConstraint::Pwith_module(lid, rhs) | WithConstraint::Pwith_modsubst(lid, rhs) => {
                self.located(lid);
                self.located(rhs);
            }
        }
    }

    fn module_type_desc(&mut self, desc: &mut ModuleTypeDesc) {
        match desc {
            ModuleTypeDesc::Pmty_ident(lid) | ModuleTypeDesc::Pmty_alias(lid) => {
                self.located(lid);
            }
            ModuleTypeDesc::Pmty_signature(items) => {
                let original = std::mem::take(items);
                match map_signature_items_with_mapper(&original, self.arena, true) {
                    Ok(mapped) => **items = mapped,
                    Err(error) => {
                        *items = original;
                        self.error = Some(error);
                    }
                }
            }
            ModuleTypeDesc::Pmty_functor(inner) => {
                let (ref mut name, ref mut arg, ref mut body) = **inner;
                self.located(name);
                if let Some(arg) = arg {
                    self.mod_type_idx(arg);
                }
                self.mod_type_idx(body);
            }
            ModuleTypeDesc::Pmty_with(inner) => {
                let (ref mut mty, ref mut constraints) = **inner;
                self.mod_type_idx(mty);
                for constraint in constraints.iter_mut() {
                    self.with_constraint(constraint);
                }
            }
            ModuleTypeDesc::Pmty_typeof(expr) => self.mod_expr_idx(expr),
            ModuleTypeDesc::Pmty_extension(ext) => self.extension(ext),
        }
    }

    fn module_binding(&mut self, binding: &mut ModuleBinding) {
        self.located(&mut binding.pmb_name);
        self.mod_expr_idx(&mut binding.pmb_expr);
        self.attributes(&mut binding.pmb_attributes);
        self.loc(&mut binding.pmb_loc);
    }

    fn module_declaration(&mut self, decl: &mut ModuleDeclaration) {
        self.located(&mut decl.pmd_name);
        self.mod_type_idx(&mut decl.pmd_type);
        self.attributes(&mut decl.pmd_attributes);
        self.loc(&mut decl.pmd_loc);
    }

    fn module_type_declaration(&mut self, decl: &mut ModuleTypeDeclaration) {
        self.located(&mut decl.pmtd_name);
        if let Some(mty) = &mut decl.pmtd_type {
            self.mod_type_idx(mty);
        }
        self.attributes(&mut decl.pmtd_attributes);
        self.loc(&mut decl.pmtd_loc);
    }

    fn open_description(&mut self, open: &mut OpenDescription) {
        self.located(&mut open.popen_lid);
        self.loc(&mut open.popen_loc);
        self.attributes(&mut open.popen_attributes);
    }

    fn include_declaration(&mut self, include: &mut IncludeDeclaration) {
        self.mod_expr_idx(&mut include.pincl_mod);
        self.loc(&mut include.pincl_loc);
        self.attributes(&mut include.pincl_attributes);
    }

    fn include_description(&mut self, include: &mut IncludeDescription) {
        self.mod_type_idx(&mut include.pincl_mod);
        self.loc(&mut include.pincl_loc);
        self.attributes(&mut include.pincl_attributes);
    }

    fn constructor_arguments(&mut self, args: &mut ConstructorArguments) {
        match args {
            ConstructorArguments::Pcstr_tuple(types) => {
                for typ in types {
                    self.core_type_idx(typ);
                }
            }
            ConstructorArguments::Pcstr_record(fields) => {
                for field in fields {
                    self.label_declaration(field);
                }
            }
        }
    }

    fn constructor_declaration(&mut self, decl: &mut ConstructorDeclaration) {
        self.located(&mut decl.pcd_name);
        self.constructor_arguments(&mut decl.pcd_args);
        if let Some(res) = &mut decl.pcd_res {
            self.core_type_idx(res);
        }
        self.loc(&mut decl.pcd_loc);
        self.attributes(&mut decl.pcd_attributes);
    }

    fn label_declaration(&mut self, decl: &mut LabelDeclaration) {
        self.located(&mut decl.pld_name);
        self.core_type_idx(&mut decl.pld_type);
        self.loc(&mut decl.pld_loc);
        self.attributes(&mut decl.pld_attributes);
    }

    fn type_kind(&mut self, kind: &mut TypeKind) {
        match kind {
            TypeKind::Ptype_abstract | TypeKind::Ptype_open => {}
            TypeKind::Ptype_variant(constructors) => {
                for decl in constructors {
                    self.constructor_declaration(decl);
                }
            }
            TypeKind::Ptype_record(fields) => {
                for field in fields {
                    self.label_declaration(field);
                }
            }
        }
    }

    fn type_declaration(&mut self, decl: &mut TypeDeclaration) {
        self.located(&mut decl.ptype_name);
        for (typ, _) in decl.ptype_params.iter_mut() {
            self.core_type_idx(typ);
        }
        for (lhs, rhs, loc) in decl.ptype_cstrs.iter_mut() {
            self.core_type_idx(lhs);
            self.core_type_idx(rhs);
            self.loc(loc);
        }
        self.type_kind(&mut decl.ptype_kind);
        if let Some(manifest) = &mut decl.ptype_manifest {
            self.core_type_idx(manifest);
        }
        self.attributes(&mut decl.ptype_attributes);
        self.loc(&mut decl.ptype_loc);
    }

    fn type_extension(&mut self, ext: &mut TypeExtension) {
        self.located(&mut ext.ptyext_path);
        for (typ, _) in ext.ptyext_params.iter_mut() {
            self.core_type_idx(typ);
        }
        for ctor in ext.ptyext_constructors.iter_mut() {
            self.extension_constructor(ctor);
        }
        self.attributes(&mut ext.ptyext_attributes);
    }

    fn extension_constructor(&mut self, ext: &mut ExtensionConstructor) {
        self.located(&mut ext.pext_name);
        self.extension_constructor_kind(&mut ext.pext_kind);
        self.loc(&mut ext.pext_loc);
        self.attributes(&mut ext.pext_attributes);
    }

    fn extension_constructor_kind(&mut self, kind: &mut ExtensionConstructorKind) {
        match kind {
            ExtensionConstructorKind::Pext_decl(args, res) => {
                self.constructor_arguments(args);
                if let Some(res) = res {
                    self.core_type_idx(res);
                }
            }
            ExtensionConstructorKind::Pext_rebind(lid) => self.located(lid),
        }
    }

    fn structure_item(&mut self, item: &mut StructureItem) {
        let derived = super::derive::is_derived_item(item, self.arena);
        let reason = self.arena.derived_census.as_ref().and_then(|c| c.general_group(item));
        self.loc(&mut item.pstr_loc);
        self.structure_item_desc(&mut item.pstr_desc);
        if derived {
            super::derive::mark_generated_item(item, self.arena);
        }
        if let (Some(census), Some(reason), StructureItemDesc::Pstr_value((_, group))) =
            (&mut self.arena.derived_census, reason, &item.pstr_desc)
        {
            census.set_general_group(group.start(), reason);
        }
    }

    fn structure_item_desc(&mut self, desc: &mut StructureItemDesc) {
        match desc {
            StructureItemDesc::Pstr_eval(inner) => {
                let (ref mut expr, ref mut attrs) = **inner;
                self.expression_idx(expr);
                self.attributes(attrs);
            }
            StructureItemDesc::Pstr_value(inner) => {
                let (_, ref mut bindings) = *inner;
                let mut new_bindings = self.arena.vb_list(*bindings).to_vec();
                for binding in new_bindings.iter_mut() {
                    self.value_binding(binding);
                }
                *bindings = self.arena.push_vb_list(&new_bindings);
            }
            // A plan holds no syntax to clone.
            StructureItemDesc::Pstr_derived(_) => {}
            StructureItemDesc::Pstr_primitive(vd) => self.value_description(vd),
            StructureItemDesc::Pstr_type(inner) => {
                let (_, ref mut decls) = **inner;
                for decl in decls.iter_mut() {
                    self.type_declaration(decl);
                }
            }
            StructureItemDesc::Pstr_typext(ext) => self.type_extension(ext),
            StructureItemDesc::Pstr_exception(ext) => self.extension_constructor(ext),
            StructureItemDesc::Pstr_module(binding) => self.module_binding(binding),
            StructureItemDesc::Pstr_recmodule(bindings) => {
                for binding in bindings.iter_mut() {
                    self.module_binding(binding);
                }
            }
            StructureItemDesc::Pstr_modtype(decl) => self.module_type_declaration(decl),
            StructureItemDesc::Pstr_open(open) => self.open_description(open),
            StructureItemDesc::Pstr_include(include) => self.include_declaration(include),
            StructureItemDesc::Pstr_attribute(attr) => self.attribute(attr),
            StructureItemDesc::Pstr_extension(inner) => {
                let (ref mut ext, ref mut attrs) = **inner;
                self.extension(ext);
                self.attributes(attrs);
            }
            StructureItemDesc::Pstr_raw(raw) => {
                self.loc(&mut raw.name_loc);
                self.raw_source(&mut raw.source);
                self.attributes(&mut raw.attrs);
            }
        }
    }

    fn signature_item(&mut self, item: &mut SignatureItem) {
        self.loc(&mut item.psig_loc);
        self.signature_item_desc(&mut item.psig_desc);
    }

    fn signature_item_desc(&mut self, desc: &mut SignatureItemDesc) {
        match desc {
            SignatureItemDesc::Psig_value(vd) => self.value_description(vd),
            SignatureItemDesc::Psig_type(inner) => {
                let (_, ref mut decls) = **inner;
                for decl in decls.iter_mut() {
                    self.type_declaration(decl);
                }
            }
            SignatureItemDesc::Psig_typext(ext) => self.type_extension(ext),
            SignatureItemDesc::Psig_exception(ext) => self.extension_constructor(ext),
            SignatureItemDesc::Psig_module(decl) => self.module_declaration(decl),
            SignatureItemDesc::Psig_recmodule(decls) => {
                for decl in decls.iter_mut() {
                    self.module_declaration(decl);
                }
            }
            SignatureItemDesc::Psig_modtype(decl) => self.module_type_declaration(decl),
            SignatureItemDesc::Psig_open(open) => self.open_description(open),
            SignatureItemDesc::Psig_include(include) => self.include_description(include),
            SignatureItemDesc::Psig_attribute(attr) => self.attribute(attr),
            SignatureItemDesc::Psig_extension(inner) => {
                let (ref mut ext, ref mut attrs) = **inner;
                self.extension(ext);
                self.attributes(attrs);
            }
        }
    }
}

fn clone_mapped_structure_item(
    item: &StructureItem,
    arena: &mut ParseArena,
    scope: super::derive::Scope<'_>,
) -> SpiceResult<StructureItem> {
    let mut mapped_item = item.clone();
    let mut cloner = LocCloner::new(arena, scope);
    cloner.structure_item(&mut mapped_item);
    cloner.finish()?;
    Ok(mapped_item)
}

fn clone_mapped_signature_item(
    item: &SignatureItem,
    arena: &mut ParseArena,
) -> SpiceResult<SignatureItem> {
    let mut mapped_item = item.clone();
    let mut cloner = LocCloner::new(arena, super::derive::Scope::default());
    cloner.signature_item(&mut mapped_item);
    cloner.finish()?;
    Ok(mapped_item)
}

/// The derive settings of each declaration of a group, read once from its
/// attributes; an attribute that cannot be read is the error generating the
/// declaration reports.
type GroupSettings = smallvec::SmallVec<[SpiceResult<Option<GeneratorSettings>>; 4]>;

/// The number of bindings the derive makes for a declaration: two for an
/// encoder, one for a decoder. Cost: O(1).
fn binding_count(settings: Option<GeneratorSettings>) -> usize {
    settings.map_or(0, |settings| {
        2 * usize::from(settings.do_encode) + usize::from(settings.do_decode)
    })
}

/// The path of a group of type declarations: a plan when every declaration
/// that derives classifies `Plan`, otherwise the first reason met. With the
/// census on, every binding is charged to the group's effective reason:
/// the checker types this indivisible value group in one interval.
/// Cost: O(type nodes and attributes of the group); no allocation unless two
/// declarations of the group derive.
fn classify_group(
    arena: &mut ParseArena,
    rec_flag: RecFlag,
    decls: &[TypeDeclaration],
    settings: &[Option<GeneratorSettings>],
    scope: super::derive::Scope<'_>,
) -> super::derive::Classification {
    use super::derive::Classification;
    let deriving = settings.iter().filter(|settings| settings.is_some()).count();
    let shares_names = deriving > 1 && plan::group_shares_names(decls, arena);
    let mut group = Classification::Plan;
    let mut bindings = 0;
    for (decl, settings) in decls.iter().zip(settings) {
        let count = binding_count(*settings) as u64;
        if count == 0 {
            continue;
        }
        bindings += count;
        match plan::classify_in_scope(arena, decl, rec_flag, shares_names, scope) {
            Classification::Plan => {},
            general @ Classification::General(_) => {
                if group == Classification::Plan {
                    group = general;
                }
            }
        }
    }
    if group == Classification::Plan && scope.result_shadowed
        && settings.iter().flatten().any(|settings| settings.do_decode)
    {
        group = Classification::General(super::derive::GeneralReason::ShadowedResultConstructor);
    }
    if let Some(census) = arena.derived_census.as_mut() {
        census.paths.add(group, bindings);
    }
    group
}

fn map_structure_item_spice(
    item: &StructureItem,
    arena: &mut ParseArena,
    mapper_active: bool,
    scope: super::derive::Scope<'_>,
) -> SpiceResult<Vec<StructureItem>> {
    match &item.pstr_desc {
        StructureItemDesc::Pstr_type(inner) => {
            let (ref rec_flag, ref decls) = **inner;
            // The settings are read once, for the classification and for
            // whichever of the plan and the syntax is then made.
            let settings: GroupSettings = decls
                .iter()
                .map(|decl| get_generator_settings_from_attributes(&decl.ptype_attributes, arena))
                .collect();
            // A group that takes a plan generates no syntax: it is classified
            // from its declarations alone, before anything is generated.
            let classification = if let Ok(settings) = settings
                .iter()
                .cloned()
                .collect::<SpiceResult<smallvec::SmallVec<[Option<GeneratorSettings>; 4]>>>()
                && settings.iter().any(|settings| settings.is_some())
            {
                Some((classify_group(arena, *rec_flag, decls, &settings, scope), settings))
            } else {
                None
            };
            if let Some((super::derive::Classification::Plan, ref settings)) = classification {
                let mapped_item = clone_mapped_structure_item(item, arena, scope)?;
                let value_item = StructureItem {
                    pstr_desc: StructureItemDesc::Pstr_derived(plan::build(arena, decls, settings, scope)),
                    pstr_loc: arena.dummy_loc(),
                };
                return Ok(vec![mapped_item, value_item]);
            }
            let reason = classification.as_ref().and_then(|(classification, _)| match classification {
                super::derive::Classification::General(reason) => Some(*reason),
                super::derive::Classification::Plan => None,
            });
            let mut vbs = Vec::new();
            for (decl, settings) in decls.iter().zip(settings) {
                let generated = map_type_decl_structure(decl, settings?, arena)?;
                if arena.derived_census.is_some() {
                    let before = arena.derived_census.as_ref().unwrap().shape_nodes.len();
                    super::derive::record_shapes(decl, decls, *rec_flag == RecFlag::Recursive, &generated, arena);
                    if let Some(reason) = reason {
                        let census = arena.derived_census.as_mut().unwrap();
                        census.general_syntax_nodes[reason.census_index()] +=
                            census.shape_nodes[before..].iter().sum::<u64>();
                    }
                }
                vbs.extend(generated);
            }

            if vbs.is_empty() {
                if mapper_active {
                    Ok(vec![clone_mapped_structure_item(item, arena, scope)?])
                } else {
                    Ok(vec![item.clone()])
                }
            } else {
                let mapped_item = clone_mapped_structure_item(item, arena, scope)?;

                let general = arena.push_vb_list(&vbs);
                if let (Some(census), Some(reason)) = (&mut arena.derived_census, reason) {
                    census.set_general_group(general.start(), reason);
                }
                let value_item = StructureItem {
                    pstr_desc: StructureItemDesc::Pstr_value((*rec_flag, general)),
                    pstr_loc: arena.dummy_loc(),
                };
                super::derive::mark_generated_item(&value_item, arena);
                Ok(vec![mapped_item, value_item])
            }
        }
        _ => {
            if mapper_active || structure_item_contains_spice_type_decl(item, arena) {
                Ok(vec![clone_mapped_structure_item(item, arena, scope)?])
            } else {
                Ok(vec![item.clone()])
            }
        }
    }
}

fn add_encoder_params(
    param_names: &[String],
    result_type: CoreType,
    arena: &mut ParseArena,
) -> CoreType {
    if param_names.is_empty() {
        return result_type;
    }
    let mut res = result_type;
    for name in param_names.iter().rev() {
        let arg_type = mk_type_arrow(mk_type_var(name, arena), ctyp_json_t(arena), arena);
        res = mk_type_arrow(arg_type, res, arena);
    }
    res
}

fn make_result_type(value_type: CoreType, arena: &mut ParseArena) -> CoreType {
    let decode_error = mk_type_constr_with_lid_loc(
        lident_path_parse(arena, &["Spice", "decodeError"]),
        arena.dummy_loc(),
        vec![],
        arena,
    );
    let result_lid = {
        let lident_name = arena.intern_string("result");
        arena.push_lident_from_idx(lident_name)
    };
    mk_type_constr_with_lid_loc(
        result_lid,
        arena.dummy_loc(),
        vec![value_type, decode_error],
        arena,
    )
}

fn add_decoder_params(
    param_names: &[String],
    result_type: CoreType,
    arena: &mut ParseArena,
) -> CoreType {
    if param_names.is_empty() {
        return result_type;
    }
    let mut res = result_type;
    for name in param_names.iter().rev() {
        let decoder_param = mk_type_arrow(
            ctyp_json_t(arena),
            make_result_type(mk_type_var(name, arena), arena),
            arena,
        );
        res = mk_type_arrow(decoder_param, res, arena);
    }
    res
}

fn generate_sig_decls(
    settings: GeneratorSettings,
    type_name: &str,
    locs: CodecLocs,
    param_names: &[String],
    optional_encoder: bool,
    arena: &mut ParseArena,
) -> Vec<SignatureItem> {
    let mut decls = Vec::new();

    let type_args: Vec<CoreType> = param_names.iter().map(|p| mk_type_var(p, arena)).collect();
    let type_lid = {
        let lident_name = arena.intern_string(type_name);
        arena.push_lident_from_idx(lident_name)
    };
    let value_type = mk_type_constr(type_lid, type_args, arena);

    if settings.do_encode {
        for suffix in [ENCODER_FUNC_SUFFIX, VALUE_ENCODER_FUNC_SUFFIX] {
            // signature.ml `map_type_decl`: a top-level `option` type encodes
            // to `option<JSON.t>` (`ctyp_optional_json_t`); its value
            // encoder still gives `JSON.t`.
            let result_type = if optional_encoder && suffix == ENCODER_FUNC_SUFFIX {
                let option = {
                    let name = arena.intern_string("option");
                    arena.push_lident_from_idx(name)
                };
                let json = ctyp_json_t_const(arena);
                mk_type_constr(option, vec![json], arena)
            } else {
                ctyp_json_t(arena)
            };
            let base = mk_type_arrow(value_type.clone(), result_type, arena);
            let ty = add_encoder_params(param_names, base, arena);
            let name = format!("{}{}", type_name, suffix);
            decls.push(codec_value_description(name, locs.encoder, ty, arena));
        }
    }

    if settings.do_decode {
        let base = mk_type_arrow(
            ctyp_json_t(arena),
            make_result_type(value_type, arena),
            arena,
        );
        let ty = add_decoder_params(param_names, base, arena);
        let name = format!("{}{}", type_name, DECODER_FUNC_SUFFIX);
        decls.push(codec_value_description(name, locs.decoder, ty, arena));
    }

    decls
}

/// `let name: ty` at `loc` (see [`CodecLocs`]). The value's location in
/// the signature is the item's (typedecl.ml:1883-1889). A signature value
/// is checked for use too (a local module's signature), so it allows warning
/// 32 like the binding.
fn codec_value_description(name: String, loc: LocIdx, ty: CoreType, arena: &mut ParseArena) -> SignatureItem {
    let name_idx = arena.push_string(name);
    let attributes = vec![unused_value_warning_attribute(arena)].into();
    let vd = ValueDescription {
        pval_jsx_component: None,
        pval_name: Located::new(name_idx, arena.clone_loc(loc)),
        pval_type: arena.push_core_type(ty),
        pval_prim: None,
        pval_attributes: attributes,
        pval_loc: arena.clone_loc(loc),
    };
    SignatureItem {
        psig_desc: SignatureItemDesc::Psig_value(Box::new(vd)),
        psig_loc: arena.clone_loc(loc),
    }
}

fn map_signature_item_spice(
    item: &SignatureItem,
    arena: &mut ParseArena,
    mapper_active: bool,
) -> SpiceResult<Vec<SignatureItem>> {
    match &item.psig_desc {
        SignatureItemDesc::Psig_type(inner) => {
            let (_, ref decls) = **inner;
            let mut generated = Vec::new();
            for decl in decls {
                let settings =
                    get_generator_settings_from_attributes(&decl.ptype_attributes, arena)?;
                if let Some(settings) = settings {
                    let param_names = get_param_names(&decl.ptype_params, arena)?;
                    let type_name = arena.get_string(decl.ptype_name.txt).to_string();
                    let optional_encoder = match decl.ptype_manifest {
                        Some(manifest) => {
                            let manifest = arena.get_core_type(manifest).clone();
                            default_option_inner_type(&manifest, arena).is_some()
                        }
                        None => false,
                    };
                    let locs = CodecLocs::of(decl, arena);
                    generated.extend(generate_sig_decls(
                        settings,
                        &type_name,
                        locs,
                        &param_names,
                        optional_encoder,
                        arena,
                    ));
                }
            }
            if generated.is_empty() {
                if mapper_active {
                    Ok(vec![clone_mapped_signature_item(item, arena)?])
                } else {
                    Ok(vec![item.clone()])
                }
            } else {
                let mut out = Vec::with_capacity(1 + generated.len());
                out.push(clone_mapped_signature_item(item, arena)?);
                out.extend(generated);
                Ok(out)
            }
        }
        _ => {
            if mapper_active || signature_item_contains_spice_type_decl(item, arena) {
                Ok(vec![clone_mapped_signature_item(item, arena)?])
            } else {
                Ok(vec![item.clone()])
            }
        }
    }
}

fn structure_contains_spice_type_decl(structure: &[StructureItem], arena: &ParseArena) -> bool {
    structure
        .iter()
        .any(|item| structure_item_contains_spice_type_decl(item, arena))
}

fn signature_contains_spice_type_decl(signature: &[SignatureItem], arena: &ParseArena) -> bool {
    signature
        .iter()
        .any(|item| signature_item_contains_spice_type_decl(item, arena))
}

/// First item containing a derive, including nested module declarations.
/// Cost: O(visited items and attributes), stopping on the first match.
pub(crate) fn first_spice_item(structure: &[StructureItem], arena: &ParseArena) -> Option<usize> {
    structure.iter().position(|item| structure_item_contains_spice_type_decl(item, arena))
}

/// Returns true when the Spice mapper should be applied over the whole structure.
pub fn structure_uses_spice_mapper(structure: &[StructureItem], arena: &ParseArena) -> bool {
    structure_contains_spice_type_decl(structure, arena)
}

/// Returns true when the Spice mapper should be applied over the whole signature.
pub fn signature_uses_spice_mapper(signature: &[SignatureItem], arena: &ParseArena) -> bool {
    signature_contains_spice_type_decl(signature, arena)
}

/// Expand the Spice codecs of one structure item. `mapper_active` tells
/// whether the Spice mapper runs over the whole structure; see
/// [`structure_uses_spice_mapper`].
/// Cost: O(visited item syntax + generated codec syntax), plus O(constructors)
/// for the standalone scope check when the mapper is active. The scoped main
/// frontend entry avoids this standalone scan by passing its prefix facts.
pub fn expand_structure_item_with_mapper(item: &StructureItem, arena: &mut ParseArena, mapper_active: bool) -> SpiceResult<Vec<StructureItem>> {
    expand_structure_item_in_scope(item, arena, mapper_active, super::derive::Scope { result_shadowed: mapper_active && super::derive::shadows_result(item, arena), ..super::derive::Scope::default() })
}

/// Expand with the local constructor scope supplied by the enclosing mapper.
/// Cost: O(type nodes plus generated syntax), without a second inference attempt.
pub fn expand_structure_item_in_scope(
    item: &StructureItem,
    arena: &mut ParseArena,
    mapper_active: bool,
    scope: super::derive::Scope<'_>,
) -> SpiceResult<Vec<StructureItem>> {
    if !arena.builtin_spice_enabled() {
        return Ok(vec![item.clone()]);
    }
    map_structure_item_spice(item, arena, mapper_active, scope)
}

fn map_structure_items_with_mapper(
    structure: &[StructureItem],
    arena: &mut ParseArena,
    mapper_active: bool,
    scope: super::derive::Scope<'_>,
) -> SpiceResult<Vec<StructureItem>> {
    let mut expanded = Vec::new();
    let mut prefix = super::derive::PrefixScope::new(scope);
    for item in structure {
        #[cfg(test)]
        {
            let mut steps = arena.derived_scope_steps.get();
            steps.nested_items += 1;
            arena.derived_scope_steps.set(steps);
        }
        prefix.push(item, arena);
        // Only the items of a module expression are mapped here.
        expanded.extend(map_structure_item_spice(
            item,
            arena,
            mapper_active,
            prefix.at(prefix.len() - 1),
        )?);
    }
    Ok(expanded)
}

/// Expand the Spice codecs of one signature item. `mapper_active` tells
/// whether the Spice mapper runs over the whole signature; see
/// [`signature_uses_spice_mapper`].
pub fn expand_signature_item_with_mapper(
    item: &SignatureItem,
    arena: &mut ParseArena,
    mapper_active: bool,
) -> SpiceResult<Vec<SignatureItem>> {
    if !arena.builtin_spice_enabled() {
        return Ok(vec![item.clone()]);
    }
    map_signature_item_spice(item, arena, mapper_active)
}

fn map_signature_items_with_mapper(
    signature: &[SignatureItem],
    arena: &mut ParseArena,
    mapper_active: bool,
) -> SpiceResult<Vec<SignatureItem>> {
    let mut expanded = Vec::new();
    for item in signature {
        expanded.extend(map_signature_item_spice(item, arena, mapper_active)?);
    }
    Ok(expanded)
}

#[cfg(test)]
#[test]
fn longident_comparison_steps_are_linear_without_collecting_segments() {
    let mut arena = ParseArena::new();
    let name = arena.intern_string("M");
    let mut path = Longident::Lident(name);
    for _ in 1..10_000 { path = Longident::Ldot(Box::new(path), name); }
    assert_eq!(longident_matches_borrowed(&arena, &path, &vec!["M"; 10_000]), (true, 10_000));
    assert_eq!(longident_matches_borrowed(&arena, &path, &["different"]), (false, 1));
    // Avoid a recursive drop of the intentionally deep test path.
    while let Longident::Ldot(prefix, _) = path { path = *prefix; }
    let apply = Longident::Lapply(Box::new(Longident::Lident(name)), Box::new(Longident::Lident(name)));
    assert_eq!(longident_matches_borrowed(&arena, &apply, &[]), (true, 1));
}


#[cfg(test)]
#[test]
fn ten_thousand_nested_items_take_one_scope_visit_each() {
    let items = (0..10_000).map(|i| format!("type t{i} = C{i}\n")).collect::<String>();
    let source = format!("module Nested = {{{items}}}");
    let mut parser = crate::parser::Parser::new("scope.res", &source);
    let structure = crate::parser::module::parse_structure(&mut parser);
    assert!(!parser.has_errors());
    let mut arena = parser.into_arena();
    let StructureItemDesc::Pstr_module(module) = &structure[0].pstr_desc else { panic!("module") };
    let ModuleExprDesc::Pmod_structure(items) = &arena.get_mod_expr(module.pmb_expr).pmod_desc else { panic!("structure") };
    let items = items.clone();
    let mapped = map_structure_items_with_mapper(&items, &mut arena, true, super::derive::Scope::default()).unwrap();
    assert_eq!(mapped.len(), 10_000);
    let steps = arena.derived_scope_steps.get();
    assert_eq!(steps.nested_items, 10_000);
    assert_eq!(steps.prefix_items, 10_000);
    assert_eq!(steps.shadow_items, 10_000);
}
