//! The forms the typed tree of a unit is built for (CHECKER_REWRITE.md 10.24, decision
//! 162). The builders match on what these functions return, not on the syntax, and
//! `rows::missing` asks the same functions of every node before anything is made. No match
//! here has an arm for the rest: whoever adds a form to the syntax, to the patterns or to
//! the types has to say here whether it has a tree, and one said to have a tree does not
//! compile until the builders make it. A form without one sends the unit by the old road.

use super::super::pattern::{IMPLICIT_OPTION, Pat, PatKind, REST};
use super::super::segment::ExtraDescriptor;
use super::super::unit::Item;
use crate::binary_ast::derive::plan::DerivedIdx;
use crate::parse_arena::{
    CaseList, CoreTypeIdx, ExprFieldList, ExprIdx, ExprList, LidentIdx, Located, ParseArena,
    StrIdx, TypeList, VbList,
};
use crate::parser::ast::{
    Attributes, Constant, CoreTypeDesc, ExpressionDesc as Parsed, ModuleBinding, OpenDescription,
    OverrideFlag, PexpApply, PexpBraces, PexpFun, RecFlag, StringLoc, TypeArg, TypeDeclaration,
    ValueBinding, ValueDescription,
};

/// Why a unit the checker accepts is not compiled from its rows. It is the reason the
/// driver logs as `tc-kept`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Missing {
    /// A warning, or a report that is refused.
    Warning,
    /// `#a`, as an expression, a pattern or a part of a type.
    PolyVariant,
    /// An object, its members, or its type.
    Object,
    /// The end of a closed row, of an object as of a polymorphic variant: the reason only
    /// when neither is there.
    RowEnd,
    /// `(e :> t)`.
    Coercion,
    /// A pattern `...t` or `#...t`.
    PatternSpread,
    /// A pattern on an extensible type.
    ExtensionPattern,
    /// A mark on a pattern that [`pattern`] does not know.
    PatternMark,
    /// A module as a value, or its type.
    Package,
    /// `Tsubst`, which no type of a checked unit has.
    Substitution,
    Async,
    LocallyAbstractType,
    Jsx,
    Template,
    Dict,
    LiteralSpread,
    Loop,
    Raw,
    Regexp,
    Todo,
    Try,
    Assert,
    LocalException,
    LocalModule,
    Extension,
    /// A module of a unit whose declarations GenType reads.
    Module,
    /// A module of `%%private(..)`, which no signature has.
    HiddenModule,
    /// A value of a module that a later one of its name hides: today's checker puts a
    /// coercion around such a module (`simplify_signature`,
    /// compiler/ml/typemod.ml:1263-1282).
    HiddenMember,
    /// An exception: the item, and what no function here sees, `Rows::unbridged`. That is
    /// a `switch` with a case `exception _` or `exception e`, whose pattern has no mark, so
    /// that it would be a case of the value, and an exception that is built, `Not_found`
    /// or `Failure("")`, which is a constructor by its syntax. (R5b-6)
    Exception,
    /// The walk declined the item.
    Item,
    /// A type of another unit that is declared in a module type there, so that no path
    /// from the unit names it. The checker declines a path to one
    /// (`Declined::AbstractModule`), but not through an alias of the module around it,
    /// whose declaration is entered beside the type the alias spells.
    ///
    /// It gets no form and no exception until the checker tells the types of two modules
    /// of one named module type apart when aliases lead to them: it takes them for one
    /// type (`[Mid.Kj.C, Mid.Kv.C]` with `Kj = W.J`, `Kv = V.J`, `W: S` and `V: S`), and
    /// only this reason sends such a unit to today's checker, which refuses it.
    Unnamed,
}

/// An expression the tree has a node for.
pub(in crate::tc) enum Form<'a> {
    Braces(&'a PexpBraces),
    Constraint(ExprIdx),
    Ident(Located<LidentIdx>),
    Constant(Constant),
    Let(RecFlag, VbList, ExprIdx),
    Function(&'a PexpFun),
    Apply(&'a PexpApply),
    If(ExprIdx, ExprIdx, Option<ExprIdx>),
    Match(ExprIdx, CaseList),
    Construct(Located<LidentIdx>, Located<ExprList>),
    Record(ExprFieldList, Option<ExprIdx>),
    Field(ExprIdx, Located<LidentIdx>),
    SetField(ExprIdx, Located<LidentIdx>, ExprIdx),
    Tuple(ExprList),
    Array(ExprList),
    Sequence(ExprIdx, ExprIdx),
    Open(OverrideFlag, Located<LidentIdx>, ExprIdx),
}

/// Whether each `let` has its type beside the pattern, if any, and none of its own
/// (`let f: type a. a => a = ..`), which only the arena says. One lookup a binding.
fn plain(arena: &ParseArena, bindings: &[ValueBinding]) -> Result<(), Missing> {
    for binding in bindings {
        #[cfg(test)]
        crate::tc::steps::tick();
        if arena.value_constraint(binding.pvb_pat).is_some() {
            return Err(Missing::LocallyAbstractType);
        }
    }
    Ok(())
}

/// O(1); a function one lookup, a `let` one a binding.
pub(in crate::tc) fn expression<'a>(
    arena: &ParseArena,
    desc: &'a Parsed,
) -> Result<Form<'a>, Missing> {
    Err(match desc {
        Parsed::Pexp_braces(braces) => return Ok(Form::Braces(braces)),
        Parsed::Pexp_constraint(parts) => return Ok(Form::Constraint(parts.0)),
        Parsed::Pexp_ident(lid) => return Ok(Form::Ident(*lid)),
        Parsed::Pexp_constant(constant) => return Ok(Form::Constant(*constant)),
        Parsed::Pexp_let((recursive, bindings, below)) => {
            plain(arena, arena.vb_list(*bindings))?;
            return Ok(Form::Let(*recursive, *bindings, *below));
        }
        Parsed::Pexp_fun(fun) => {
            // Every field, so that a new one is looked at here. The arity is the parser's.
            let PexpFun {
                arg_label: _,
                default: _,
                lhs: _,
                rhs: _,
                arity: _,
                is_async,
            } = &**fun;
            if *is_async {
                Missing::Async
            } else if !arena.nary_fun_newtypes(fun).is_empty() {
                Missing::LocallyAbstractType
            } else {
                return Ok(Form::Function(fun));
            }
        }
        Parsed::Pexp_apply(apply) => return Ok(Form::Apply(apply)),
        Parsed::Pexp_ifthenelse(parts) => return Ok(Form::If(parts.0, parts.1, parts.2)),
        Parsed::Pexp_ternary(parts) => return Ok(Form::If(parts.0, parts.1, Some(parts.2))),
        Parsed::Pexp_match((matched, cases)) => return Ok(Form::Match(*matched, *cases)),
        Parsed::Pexp_construct(lid, parts) => return Ok(Form::Construct(*lid, *parts)),
        Parsed::Pexp_record((fields, spread)) => return Ok(Form::Record(*fields, *spread)),
        Parsed::Pexp_field(record, lid) => return Ok(Form::Field(*record, *lid)),
        Parsed::Pexp_setfield(set) => return Ok(Form::SetField(set.0, set.1, set.2)),
        Parsed::Pexp_tuple(parts) => return Ok(Form::Tuple(*parts)),
        Parsed::Pexp_array(parts) => return Ok(Form::Array(*parts)),
        Parsed::Pexp_variant(_) => Missing::PolyVariant,
        Parsed::Pexp_object_get(_)
        | Parsed::Pexp_object_set(_)
        | Parsed::Pexp_object_literal(_) => Missing::Object,
        Parsed::Pexp_coerce(_) => Missing::Coercion,
        Parsed::Pexp_sequence(first, rest) => return Ok(Form::Sequence(*first, *rest)),
        Parsed::Pexp_jsx_element(_) => Missing::Jsx,
        Parsed::Pexp_template(_) | Parsed::Pexp_tagged_template(_) => Missing::Template,
        Parsed::Pexp_dict(_) => Missing::Dict,
        Parsed::Pexp_spread(..) => Missing::LiteralSpread,
        Parsed::Pexp_await(_) => Missing::Async,
        Parsed::Pexp_break
        | Parsed::Pexp_continue
        | Parsed::Pexp_while(..)
        | Parsed::Pexp_for(_)
        | Parsed::Pexp_for_of(_)
        | Parsed::Pexp_for_await_of(_) => Missing::Loop,
        Parsed::Pexp_raw(_) => Missing::Raw,
        Parsed::Pexp_regexp(_) => Missing::Regexp,
        Parsed::Pexp_todo(_) => Missing::Todo,
        Parsed::Pexp_try(_) => Missing::Try,
        Parsed::Pexp_assert(_) => Missing::Assert,
        Parsed::Pexp_letexception(_) => Missing::LocalException,
        Parsed::Pexp_newtype(_) => Missing::LocallyAbstractType,
        Parsed::Pexp_pack(_) => Missing::Package,
        Parsed::Pexp_letmodule(_) => Missing::LocalModule,
        Parsed::Pexp_open(parts) => return Ok(Form::Open(parts.0, parts.1, parts.2)),
        Parsed::Pexp_extension(_) => Missing::Extension,
    })
}

/// A pattern the tree has a node for.
#[derive(Clone, Copy)]
pub(in crate::tc) enum PatForm {
    Any,
    Variable,
    Alias,
    Constant,
    Interval,
    Tuple,
    Construct,
    Record,
    Array,
    Dict,
    Or,
}

/// The marks of a pattern (`Pat::flags`) the tree has no node for, and why.
const MARKS: [(u8, Missing); 4] = {
    use super::super::pattern::{EXTENSION, FROM_SPREAD, TAGGED, TYPE_SPREAD};
    [
        (FROM_SPREAD, Missing::PatternSpread),
        (TYPE_SPREAD, Missing::PatternSpread),
        (TAGGED, Missing::PolyVariant),
        (EXTENSION, Missing::ExtensionPattern),
    ]
};

/// O(1). Of the marks two have a tree: the implicit `Some`, whose row is the constructor's,
/// and the `...rest` of a record, which the record's node has.
/// Any other bit, one this file does not know as well, has none.
pub(in crate::tc) fn pattern(pat: Pat) -> Result<PatForm, Missing> {
    let with_tree = IMPLICIT_OPTION | if pat.kind == PatKind::Record { REST } else { 0 };
    let marks = pat.flags & !with_tree;
    if marks != 0 {
        let known = MARKS.iter().find(|mark| marks & mark.0 != 0);
        return Err(known.map_or(Missing::PatternMark, |mark| mark.1));
    }
    Ok(match pat.kind {
        PatKind::Any => PatForm::Any,
        PatKind::Var => PatForm::Variable,
        PatKind::Alias => PatForm::Alias,
        PatKind::Constant => PatForm::Constant,
        PatKind::Interval => PatForm::Interval,
        PatKind::Tuple => PatForm::Tuple,
        PatKind::Construct => PatForm::Construct,
        PatKind::Record => PatForm::Record,
        PatKind::Array => PatForm::Array,
        PatKind::Dict => PatForm::Dict,
        PatKind::Or => PatForm::Or,
        PatKind::Variant => return Err(Missing::PolyVariant),
    })
}

/// A node with a descriptor of its own that `types::Types` converts.
pub(super) enum Extra {
    Poly,
    Univar(u32),
}

/// O(1).
pub(super) fn descriptor(extra: ExtraDescriptor) -> Result<Extra, Missing> {
    Err(match extra {
        ExtraDescriptor::Poly => return Ok(Extra::Poly),
        ExtraDescriptor::Univar(name) => return Ok(Extra::Univar(name)),
        ExtraDescriptor::Object | ExtraDescriptor::Field { .. } => Missing::Object,
        ExtraDescriptor::Nil => Missing::RowEnd,
        ExtraDescriptor::Variant(_) => Missing::PolyVariant,
        ExtraDescriptor::Package(_) => Missing::Package,
        ExtraDescriptor::Substitution => Missing::Substitution,
    })
}

/// A type as written that `Builder::written_type` makes.
pub(super) enum Written<'a> {
    /// `'a`, or `_`.
    Variable(Option<StrIdx>),
    Arrow(&'a TypeArg, CoreTypeIdx),
    Tuple(TypeList),
    Constructor(Located<LidentIdx>, TypeList),
    Alias(CoreTypeIdx, &'a str),
    Poly(&'a [StringLoc], CoreTypeIdx),
}

/// O(1). `rows::missing` does not ask it: a type without a form here has a descriptor
/// without one ([`descriptor`]), or the checker declined the unit.
pub(super) fn written(desc: &CoreTypeDesc) -> Result<Written<'_>, Missing> {
    Err(match desc {
        CoreTypeDesc::Ptyp_any => return Ok(Written::Variable(None)),
        CoreTypeDesc::Ptyp_var(name) => return Ok(Written::Variable(Some(*name))),
        CoreTypeDesc::Ptyp_arrow(arrow) => return Ok(Written::Arrow(&arrow.0, arrow.1)),
        CoreTypeDesc::Ptyp_tuple(parts) => return Ok(Written::Tuple(*parts)),
        CoreTypeDesc::Ptyp_constr((lid, parts)) => return Ok(Written::Constructor(*lid, *parts)),
        CoreTypeDesc::Ptyp_alias(alias) => return Ok(Written::Alias(alias.0, &alias.1)),
        CoreTypeDesc::Ptyp_poly(poly) => return Ok(Written::Poly(&poly.0, poly.1)),
        CoreTypeDesc::Ptyp_object(_) => Missing::Object,
        CoreTypeDesc::Ptyp_variant(_) => Missing::PolyVariant,
        CoreTypeDesc::Ptyp_package(_) => Missing::Package,
        CoreTypeDesc::Ptyp_extension(_) => Missing::Extension,
    })
}

/// An item of the unit the tree has an item for.
pub(in crate::tc) enum ItemForm<'a> {
    Types(bool, &'a [TypeDeclaration]),
    Values(RecFlag, &'a [ValueBinding]),
    Evaluated(ExprIdx, &'a Attributes),
    Declared(&'a ValueDescription),
    Open(&'a OpenDescription),
    /// A structure or an alias.
    Module(&'a ModuleBinding),
    /// The codecs of a type (decision 231): `rows::derived` makes their table.
    Derived(DerivedIdx),
    Nothing,
}

/// O(1); a `let` one lookup a binding.
pub(in crate::tc) fn item<'a>(arena: &ParseArena, item: Item<'a>) -> Result<ItemForm<'a>, Missing> {
    Err(match item {
        Item::Types(recursive, types) => return Ok(ItemForm::Types(recursive, types)),
        Item::Values(recursive, bindings) => {
            plain(arena, bindings)?;
            return Ok(ItemForm::Values(recursive, bindings));
        }
        Item::Evaluated(expression, attributes) => {
            return Ok(ItemForm::Evaluated(expression, attributes));
        }
        Item::Declared(value, _) => return Ok(ItemForm::Declared(value)),
        Item::Open(open) => return Ok(ItemForm::Open(open)),
        Item::Module(module) => return Ok(ItemForm::Module(module)),
        Item::Derived(item) => return Ok(ItemForm::Derived(item)),
        Item::Nothing => return Ok(ItemForm::Nothing),
        Item::Exception(_) => Missing::Exception,
        Item::Declined(_) => Missing::Item,
    })
}

/// The form of a node of the unit held: `rows::missing` asked for all of them.
pub(super) fn asked<T>(form: Result<T, Missing>) -> T {
    form.unwrap_or_else(|missing| unreachable!("`rows::missing` passed over {missing:?}"))
}
