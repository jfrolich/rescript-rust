//! The forms the typed tree of a unit is built for (CHECKER_REWRITE.md 10.24, decision
//! 162). The builders match on what these functions return, not on the syntax, and
//! `rows::missing` asks the same functions of every node before anything is made. No match
//! here has an arm for the rest: whoever adds a form to the syntax, to the patterns or to
//! the types has to say here whether it has a tree, and one said to have a tree does not
//! compile until the builders make it. A form without one sends the unit by the old road.

use super::super::graph::Ty;
use super::super::pattern::{EXTENSION, IMPLICIT_OPTION, Pat, PatKind, REST, TAGGED, TYPE_SPREAD};
use super::super::segment::ExtraDescriptor;
use super::super::unit::Item;
use super::super::walk::raw::{RawCode, raw_code};
use crate::binary_ast::derive::plan::DerivedIdx;
use crate::parse_arena::{
    CaseList, CoreTypeIdx, ExprFieldList, ExprIdx, ExprList, LidentIdx, Located, ParseArena,
    PatIdx, SpreadElementList, StrIdx, TypeList, VbList,
};
use crate::parser::ast::{
    Attributes, ClosedFlag, Constant, CoreTypeDesc, DictEntry, DirectionFlag,
    ExpressionDesc as Parsed, ExtensionConstructor, Label, Loc, ObjectField, OpenDescription,
    OverrideFlag, PexpApply, PexpBraces, PexpFun, PexpTaggedTemplate, PexpTemplate, RecFlag,
    RowField, SpreadKind, StringLoc, TypeArg, TypeDeclaration, ValueBinding, ValueDescription,
};

/// Why a unit the checker accepts is not compiled from its rows. It is the reason the
/// driver logs as `tc-kept`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Missing {
    /// A warning, or a report that is refused.
    Warning,
    /// A pattern `...t`.
    PatternSpread,
    /// A mark on a pattern that [`pattern`] does not know.
    PatternMark,
    /// A module as a value, or its type.
    Package,
    /// `Tsubst`, which no type of a checked unit has.
    Substitution,
    /// `async` or `await` without the externals of the runtime they are calls of.
    Async,
    LocallyAbstractType,
    Jsx,
    Raw,
    Regexp,
    Todo,
    LocalModule,
    /// A module with `@internal.local` that is an alias, or has a type or a module in it: nothing
    /// publishes their declarations. `%%private(..)` takes none of them.
    HiddenModule,
    /// A module of an interface, on either side, or a module type.
    Module,
    Extension,
    /// What no function here sees, `Rows::unbridged`.
    Unbridged,
    /// An exception whose declaration the bridge does not find. No program is known to have
    /// one; it is a reason, and no panic, because a program that has one is right.
    UnknownException,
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
    /// The source of `(e :> t)`.
    Coercion(ExprIdx),
    Ident(Located<LidentIdx>),
    Constant(Constant),
    Let(RecFlag, VbList, ExprIdx),
    /// `async` too.
    Function(&'a PexpFun),
    Await(ExprIdx),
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
    /// The tag and its arguments as written.
    Variant(&'a str, Located<ExprList>),
    Object(&'a [(Loc<Label>, ExprIdx)]),
    ObjectGet(ExprIdx, &'a Loc<Label>),
    ObjectSet(ExprIdx, &'a Loc<Label>, ExprIdx),
    Open(OverrideFlag, Located<LidentIdx>, ExprIdx),
    Dict(&'a [DictEntry]),
    Loop(Loop),
    /// The body, the handlers and `finally`.
    Try(ExprIdx, CaseList, Option<ExprIdx>),
    LetException(&'a ExtensionConstructor, ExprIdx),
    Spread(SpreadKind, SpreadElementList),
    Assert(ExprIdx),
    Template(&'a PexpTemplate),
    Tagged(&'a PexpTaggedTemplate),
    /// `%raw`, and the name of the module it is written with.
    Raw(&'a StringLoc, RawCode<'a>),
}

/// A loop, or a jump in one.
#[derive(Clone, Copy)]
pub(in crate::tc) enum Loop {
    Break,
    Continue,
    /// The condition and the body.
    While(ExprIdx, ExprIdx),
    /// The index, the bounds and the body.
    For(PatIdx, [ExprIdx; 2], DirectionFlag, ExprIdx),
    /// The variable, the collection, the body, and whether it is `for await`.
    Of(PatIdx, ExprIdx, ExprIdx, bool),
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
    arena: &'a ParseArena,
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
                is_async: _,
            } = &**fun;
            if !arena.nary_fun_newtypes(fun).is_empty() {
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
        Parsed::Pexp_dict(entries) => return Ok(Form::Dict(entries)),
        Parsed::Pexp_try((body, cases, finally)) => {
            return Ok(Form::Try(*body, *cases, *finally));
        }
        Parsed::Pexp_letexception(parts) => return Ok(Form::LetException(&parts.0, parts.1)),
        Parsed::Pexp_break => return Ok(Form::Loop(Loop::Break)),
        Parsed::Pexp_continue => return Ok(Form::Loop(Loop::Continue)),
        Parsed::Pexp_while(condition, body) => {
            return Ok(Form::Loop(Loop::While(*condition, *body)));
        }
        Parsed::Pexp_for(parts) => {
            let (index, low, high, direction, body) = **parts;
            return Ok(Form::Loop(Loop::For(index, [low, high], direction, body)));
        }
        Parsed::Pexp_for_of(parts) => {
            return Ok(Form::Loop(Loop::Of(parts.0, parts.1, parts.2, false)));
        }
        Parsed::Pexp_for_await_of(parts) => {
            return Ok(Form::Loop(Loop::Of(parts.0, parts.1, parts.2, true)));
        }
        Parsed::Pexp_spread(kind, elements) => return Ok(Form::Spread(*kind, *elements)),
        Parsed::Pexp_assert(condition) => return Ok(Form::Assert(*condition)),
        Parsed::Pexp_template(template) => return Ok(Form::Template(template)),
        Parsed::Pexp_tagged_template(template) => return Ok(Form::Tagged(template)),
        Parsed::Pexp_variant(parts) => return Ok(Form::Variant(&parts.0, parts.1)),
        Parsed::Pexp_object_get(parts) => return Ok(Form::ObjectGet(parts.0, &parts.1)),
        Parsed::Pexp_object_set(parts) => {
            return Ok(Form::ObjectSet(parts.0, &parts.1, parts.2));
        }
        Parsed::Pexp_object_literal(fields) => return Ok(Form::Object(fields)),
        Parsed::Pexp_coerce(parts) => return Ok(Form::Coercion(parts.0)),
        Parsed::Pexp_sequence(first, rest) => return Ok(Form::Sequence(*first, *rest)),
        Parsed::Pexp_jsx_element(_) => Missing::Jsx,
        Parsed::Pexp_await(operand) => return Ok(Form::Await(*operand)),
        Parsed::Pexp_raw(_) => Missing::Raw,
        Parsed::Pexp_regexp(_) => Missing::Regexp,
        Parsed::Pexp_todo(_) => Missing::Todo,
        Parsed::Pexp_newtype(_) => Missing::LocallyAbstractType,
        Parsed::Pexp_pack(_) => Missing::Package,
        Parsed::Pexp_letmodule(parts) => match raw_code(arena, parts) {
            Some(code) => return Ok(Form::Raw(&parts.0, code)),
            None => Missing::LocalModule,
        },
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
    /// Its one child is its argument.
    Variant,
}

/// The marks of a pattern (`Pat::flags`) the tree has no node for, and why.
const MARKS: [(u8, Missing); 2] = {
    use super::super::pattern::FROM_SPREAD;
    [
        (FROM_SPREAD, Missing::PatternSpread),
        (TYPE_SPREAD, Missing::PatternSpread),
    ]
};

/// O(1). Of the marks five have a tree: the implicit `Some`, whose row is the constructor's,
/// the `...rest` of a record, which the record's node has, that of an exception, that of a
/// tag, whose row has its name, and that of `#...t`, which is written out.
/// Any other bit, one this file does not know as well, has none.
pub(in crate::tc) fn pattern(pat: Pat) -> Result<PatForm, Missing> {
    let with_tree = IMPLICIT_OPTION
        | match pat.kind {
            PatKind::Record => REST,
            PatKind::Construct => EXTENSION,
            PatKind::Variant => TAGGED,
            // `#...t`: the or-pattern of its tags is what the tree has.
            PatKind::Or => TYPE_SPREAD,
            _ => 0,
        };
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
        PatKind::Variant => PatForm::Variant,
    })
}

/// A node with a descriptor of its own that `types::Types` converts.
pub(super) enum Extra {
    Poly,
    Univar(u32),
    /// Its row in `Extras::variants`.
    Variant(u32),
    Object,
    /// A field of an object: its name, and its cell in the graph (`rows::cell_node`).
    Field(u32, Ty),
    /// The end of a closed row or object.
    Nil,
}

/// O(1).
pub(super) fn descriptor(extra: ExtraDescriptor) -> Result<Extra, Missing> {
    Err(match extra {
        ExtraDescriptor::Poly => return Ok(Extra::Poly),
        ExtraDescriptor::Univar(name) => return Ok(Extra::Univar(name)),
        ExtraDescriptor::Object => return Ok(Extra::Object),
        ExtraDescriptor::Field { name, mutability } => {
            return Ok(Extra::Field(name, Ty(mutability)));
        }
        ExtraDescriptor::Nil => return Ok(Extra::Nil),
        ExtraDescriptor::Variant(row) => return Ok(Extra::Variant(row)),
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
    Variant(&'a [RowField], ClosedFlag, Option<&'a [Label]>),
    Object(&'a [ObjectField], ClosedFlag),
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
        CoreTypeDesc::Ptyp_variant(row) => {
            return Ok(Written::Variant(&row.0, row.1, row.2.as_deref()));
        }
        CoreTypeDesc::Ptyp_object(object) => return Ok(Written::Object(&object.0, object.1)),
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
    Module,
    Exception(&'a ExtensionConstructor),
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
        Item::Module(_) | Item::ModuleOf(_) => return Ok(ItemForm::Module),
        Item::Exception(declared) => return Ok(ItemForm::Exception(declared)),
        Item::Derived(item) => return Ok(ItemForm::Derived(item)),
        Item::Nothing | Item::Warnings(_) => return Ok(ItemForm::Nothing),
        Item::ModuleType(_) => Missing::Module,
        Item::Declined(_) => Missing::Item,
    })
}

/// The form of a node of the unit held: `rows::missing` asked for all of them.
pub(super) fn asked<T>(form: Result<T, Missing>) -> T {
    form.unwrap_or_else(|missing| unreachable!("`rows::missing` passed over {missing:?}"))
}
