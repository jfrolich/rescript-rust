//! J facts, computed from immediate operands, never expression-depth walks.
use crate::bir::{Bir, Constant, JsPayload, NodeFlags, NodeId, PropertyKey, View};
use crate::js_ir::{BinOp, arena::FieldPos};

/// B:102 expression_has_no_side_effects (js_analyzer.ml:105).
/// Work is O(arity), with one cached fact read per immediate operand.
/// `None` identifies a non-J node (Var is shared between L and J).
pub(crate) fn purity(
    b: &Bir,
    id: NodeId,
    child: impl Fn(NodeId) -> bool,
) -> Option<bool> {
    let view = b.view(id);
    Some(match view {
        View::Var { .. }
        | View::JQualified { .. }
        | View::JNumber { .. }
        | View::JStr { .. }
        | View::JJson { .. }
        | View::JBool
        | View::JNull
        | View::JUndefined
        | View::JFun { .. } => true,
        View::JDot { object, .. } => child(object),
        View::JIndex { object, index } => child(object) && child(index),
        View::JIn { left, right } | View::JStrAppend { left, right } => child(left) && child(right),
        View::JSeq { first, second } => child(first) && child(second),
        View::JIsNullish { value }
        | View::JLength { value }
        | View::JTypeof { value }
        | View::JNot { value }
        | View::JBnot { value }
        | View::JOptional { value } => child(value),
        View::JArray { values }
        | View::JBlockLit { values, .. }
        | View::JTemplate { values, .. } => values.iter().all(|&v| child(v)),
        View::JObject { values, info } => {
            let JsPayload::Object(keys) = b.javascript(info) else {
                unreachable!()
            };
            b.property_keys(*keys).iter()
                .zip(values)
                .all(|(key, &v)| *key != PropertyKey::Spread && child(v))
        }
        View::JCond {
            condition,
            then_,
            else_,
        } => child(condition) && child(then_) && child(else_),
        View::JBin { left, right } => {
            let op = b.node(id).aux();
            op != BinOp::Eq as u16
                && child(left)
                && if [BinOp::Pow, BinOp::Div, BinOp::Mod]
                        .iter()
                        .any(|x| *x as u16 == op)
                {
                    match b.view(right) {
                        View::JNumber { value } => match b.constant(value) {
                            Constant::Int(n) => op == BinOp::Pow as u16 || *n != 0,
                            Constant::Char(n) => op == BinOp::Pow as u16 || *n != 0,
                            Constant::Float(_) => true,
                            Constant::BigInt(s) => {
                                let text = b.text(*s);
                                if op == BinOp::Pow as u16 {
                                    text.starts_with('+')
                                } else {
                                    &text[1..] != "0"
                                }
                            }
                            _ => false,
                        },
                        _ => false,
                    }
                } else {
                    child(right)
                }
        }
        View::JTagged { tag, values, .. } => child(tag) && values.iter().all(|&v| child(v)),
        View::JCall { callee, args, .. } => {
            args.len() == 1 && is_array_is_array(b, callee) && child(args[0])
        }
        View::JFlatCall { .. }
        | View::JNew { .. }
        | View::JRaw { .. }
        | View::JAwait { .. }
        | View::JSpread { .. }
        | View::JRecordRest { .. }
        | View::JJsx { .. } => false,
        _ => return None,
    })
}

/// B:164 is_array_is_array_callee. Persistent globals have source order zero.
pub fn is_array_is_array(b: &Bir, id: NodeId) -> bool {
    if let View::JDot {
        object,
        property,
        position,
    } = b.view(id)
    {
        if b.node(id).aux() == 0 && position == FieldPos::NONE && b.text(property) == "isArray" {
            if let View::Var { var } = b.view(object) {
                return b.vars.name(var).as_str() == "Array"
                    && b.vars.flags(var).contains(crate::bir::VarFlags::JS_IDENT);
            }
        }
    }
    false
}

/// A cached strict fact, including shared Var leaves before L tail marking.
pub fn strictly_pure(b: &Bir, id: NodeId) -> bool {
    b.node(id).flags().contains(NodeFlags::STRICT)
}

/// E:146 is_pure_subexpression, a narrower predicate than either purity flag.
/// Cached separately so J-M0 never rescans an array/index subtree.
pub(crate) fn subexpression(b: &Bir, id: NodeId, child: impl Fn(NodeId) -> bool) -> bool {
    match b.view(id) {
        View::Var { .. } | View::JQualified { .. } | View::JStr { .. } | View::JJson { .. } | View::JNumber { .. } => true,
        View::JTemplate { .. } => b.node(id).aux() == 1,
        View::JIndex { object, index } => child(object) && child(index),
        View::JSeq { first, second } => child(first) && child(second),
        View::JArray { values } => values.iter().all(|&v| child(v)),
        _ => false,
    }
}

/// A:90 runs_no_code for the application lowering producers. This differs
/// from E:146's removable-subexpression predicate (notably for fields and
/// dotted globals), so it must not share its cached bit. Each argument owns
/// its field spine; inspect that spine iteratively, stopping at its base.
pub(crate) fn runs_no_code(b: &Bir, mut id: NodeId) -> bool {
    loop {
        match b.view(id) {
            View::Var { var } => return !b.vars.flags(var).contains(crate::bir::VarFlags::JS_GLOBAL)
                || !b.vars.name(var).as_str().contains('.'),
            View::JQualified { .. } | View::JBool | View::JStr { .. } | View::JNumber { .. } => return true,
            // `Template_literal`: one without interpolations (js_analyzer.ml:371).
            View::JTemplate { .. } => return b.node(id).aux() == 1,
            View::JDot { object, position, .. } if position.get().is_some() => id = object,
            _ => return false,
        }
    }
}

/// A:28 delay_safe. O(immediate operands), reading already-constructed child
/// facts rather than rescanning arithmetic/literal trees during sequencing.
/// Unlike purity, arbitrary property reads are not safe to defer.
pub(crate) fn delay_safe(b: &Bir, id: NodeId) -> bool {
    let safe = |node| b.node(node).flags().contains(NodeFlags::DELAY_SAFE);
    match b.view(id) {
        View::Var { var } => !b.vars.flags(var).contains(crate::bir::VarFlags::ASSIGNED)
            && !b.vars.flags(var).contains(crate::bir::VarFlags::JS_GLOBAL),
        View::JUndefined | View::JNull | View::JBool | View::JNumber { .. }
        | View::JStr { .. } | View::JJson { .. } | View::JFun { .. }
        | View::JQualified { .. } => true,
        View::JBin { left, right } => b.node(id).aux() != BinOp::Eq as u16
            && b.node(id).flags().contains(NodeFlags::PURE) && safe(left) && safe(right),
        View::JStrAppend { left, right } => safe(left) && safe(right),
        View::JNot { value } | View::JBnot { value } | View::JTypeof { value }
        | View::JIsNullish { value } | View::JOptional { value } => safe(value),
        View::JCond { condition, then_, else_ } => safe(condition) && safe(then_) && safe(else_),
        View::JTemplate { values, .. } | View::JArray { values } | View::JBlockLit { values, .. } => values.iter().all(|&v| safe(v)),
        View::JObject { values, info } => {
            let JsPayload::Object(keys) = b.javascript(info) else { unreachable!("object keys") };
            b.property_keys(*keys).iter().zip(values).all(|(k,&v)| !matches!(k,PropertyKey::Spread | PropertyKey::RecordSpread) && safe(v))
        }
        // Calls, property accesses, assignment, and statement/L nodes do not
        // establish this J-only fact.
        _ => false,
    }
}

/// X:60 duplicable. O(1): at most three immediate cached operand reads.
/// A template is duplicable without interpolations (js_of_lam_variant.ml:46).
pub(crate) fn external_duplicable(b: &Bir, id: NodeId) -> bool {
    let child = |node: NodeId| b.j_duplicable.get(node.index()).copied().unwrap_or(false);
    match b.view(id) {
        View::JUndefined | View::JBool | View::JNumber { .. } | View::JStr { .. } | View::JQualified { .. } => true,
        View::JTemplate { .. } => b.node(id).aux() == 1,
        View::Var { var } => !b.vars.flags(var).contains(crate::bir::VarFlags::JS_GLOBAL),
        View::JDot { object, position, .. } => position.get().is_some() && child(object),
        View::JIndex { object, index } => child(object) && child(index),
        View::JCond { condition, then_, else_ } => child(condition) && child(then_) && child(else_),
        _ => false,
    }
}
