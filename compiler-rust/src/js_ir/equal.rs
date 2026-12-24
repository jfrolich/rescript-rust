//! OCaml's `=` on two expressions of the JS IR.

use super::arena::*;

/// Two parts still to compare.
enum Pair {
    Expression(Expr, Expr),
    Statement(Stmt, Stmt),
}

struct Work<'j> {
    a: &'j JsArena,
    pairs: Vec<Pair>,
}

/// Whether `left` and `right` are one tree, as OCaml's structural `=` has it
/// (compiler/core/js_dump.ml:819, `when e1 = e2`): the text of a node, its
/// comment, its location when there are source maps, and what a call or block
/// is known to be. Two functions that bind a variable differ, for each binder
/// is its own. This is not `Js_analyzer.eq_expression`, the partial equality
/// the rules use (`ocaml_eq_expression`).
///
/// One step per pair of nodes read; it stops at the first that differs.
/// Equal handles are one step. Does not recurse.
pub(crate) fn same_expression(a: &JsArena, left: Expr, right: Expr) -> bool {
    same_expression_steps(a, left, right).0
}

/// [`same_expression`], and its steps.
pub(crate) fn same_expression_steps(a: &JsArena, left: Expr, right: Expr) -> (bool, usize) {
    let mut steps = 0;
    let mut work = Work {
        a,
        pairs: vec![Pair::Expression(left, right)],
    };
    while let Some(pair) = work.pairs.pop() {
        steps += 1;
        let same = match pair {
            Pair::Expression(l, r) => {
                l == r
                    || same_cold(a, a.expr_cold(l), a.expr_cold(r))
                        && work.expression(a.ek(l), a.ek(r))
            }
            Pair::Statement(l, r) => {
                l == r
                    || same_cold(a, a.stmt_cold(l), a.stmt_cold(r))
                        && work.statement(a.sk(l), a.sk(r))
            }
        };
        if !same {
            return (false, steps);
        }
    }
    (true, steps)
}

fn same_cold(a: &JsArena, l: Cold, r: Cold) -> bool {
    let loc = |cold: Cold| cold.source_loc.filter(|loc| !loc.is_none());
    same_text(a, l.comment, r.comment) && loc(l) == loc(r)
}

fn same_text(a: &JsArena, l: Option<StrId>, r: Option<StrId>) -> bool {
    l.map(|l| a.text(l)) == r.map(|r| a.text(r))
}

pub(crate) fn same_key(a: &JsArena, l: PropName, r: PropName) -> bool {
    match (l, r) {
        (PropName::Lit(l), PropName::Lit(r)) => a.text(l) == a.text(r),
        (l, r) => l == r,
    }
}

impl Work<'_> {
    fn pair(&mut self, l: Expr, r: Expr) -> bool {
        self.pairs.push(Pair::Expression(l, r));
        true
    }

    fn optional(&mut self, l: Option<Expr>, r: Option<Expr>) -> bool {
        match (l, r) {
            (Some(l), Some(r)) => self.pair(l, r),
            (l, r) => l.is_none() && r.is_none(),
        }
    }

    fn list(&mut self, l: ExprList, r: ExprList) -> bool {
        let (l, r) = (self.a.exprs(l), self.a.exprs(r));
        self.pairs
            .extend(l.iter().zip(r).map(|(l, r)| Pair::Expression(*l, *r)));
        l.len() == r.len()
    }

    fn block(&mut self, l: StmtList, r: StmtList) -> bool {
        let (l, r) = (self.a.stmts(l), self.a.stmts(r));
        self.pairs
            .extend(l.iter().zip(r).map(|(l, r)| Pair::Statement(*l, *r)));
        l.len() == r.len()
    }

    fn optional_block(&mut self, l: Option<StmtList>, r: Option<StmtList>) -> bool {
        match (l, r) {
            (Some(l), Some(r)) => self.block(l, r),
            (l, r) => l.is_none() && r.is_none(),
        }
    }

    fn properties(&mut self, l: PropList, r: PropList) -> bool {
        let a = self.a;
        let (l, r) = (a.props(l), a.props(r));
        l.len() == r.len()
            && l.iter().zip(r).all(|((l_name, l), (r_name, r))| {
                same_key(a, *l_name, *r_name) && self.pair(*l, *r)
            })
    }

    fn clause(&mut self, l: Clause, r: Clause) -> bool {
        let cold = |clause: Clause| Cold {
            comment: clause.comment,
            source_loc: clause.source_loc,
        };
        l.should_break == r.should_break
            && same_cold(self.a, cold(l), cold(r))
            && self.block(l.body, r.body)
    }

    /// Whether two nodes are equal but for their parts, which are pushed.
    fn expression(&mut self, l: ExprKind, r: ExprKind) -> bool {
        use ExprKind::*;
        let a = self.a;
        match (l, r) {
            (Null, Null) => true,
            (Bool(l), Bool(r)) => l == r,
            (Undefined { is_unit: l }, Undefined { is_unit: r }) => l == r,
            (Number(l), Number(r)) => a.number(l) == a.number(r),
            (Str(l), Str(r)) | (JsonLiteral(l), JsonLiteral(r)) => a.text(l) == a.text(r),
            (TemplateLiteral(l), TemplateLiteral(r)) => a.template(l) == a.template(r),
            (RawJsCode(l), RawJsCode(r)) => a.raw(l) == a.raw(r),
            (Var(l), Var(r)) => a.ident(l).same(&a.ident(r)),
            (Qualified(l), Qualified(r)) => a.qual(l) == a.qual(r),
            (Length(l, _), Length(r, _))
            | (IsNullOrUndefined(l), IsNullOrUndefined(r))
            | (Typeof(l), Typeof(r))
            | (JsNot(l), JsNot(r))
            | (JsBnot(l), JsBnot(r))
            | (Await(l), Await(r))
            | (Spread(l), Spread(r)) => self.pair(l, r),
            (StringAppend(l0, l1), StringAppend(r0, r1))
            | (In(l0, l1), In(r0, r1))
            | (Seq(l0, l1), Seq(r0, r1))
            | (FlatCall(l0, l1), FlatCall(r0, r1))
            | (ArrayIndex(l0, l1), ArrayIndex(r0, r1)) => self.pair(l1, r1) && self.pair(l0, r0),
            (Bin(l, l0, l1), Bin(r, r0, r1)) => l == r && self.pair(l1, r1) && self.pair(l0, r0),
            (Cond(l0, l1, l2), Cond(r0, r1, r2)) => {
                self.pair(l2, r2) && self.pair(l1, r1) && self.pair(l0, r0)
            }
            (Call(l0, l, l_info), Call(r0, r, r_info)) => {
                a.call_info(l_info).kind == a.call_info(r_info).kind
                    && self.list(l, r)
                    && self.pair(l0, r0)
            }
            (TaggedTemplate(l0, l_segments, l), TaggedTemplate(r0, r_segments, r)) => {
                a.tagged(l_segments) == a.tagged(r_segments) && self.list(l, r) && self.pair(l0, r0)
            }
            (InterpolatedTemplate(l_segments, l), InterpolatedTemplate(r_segments, r)) => {
                a.segments(l_segments) == a.segments(r_segments) && self.list(l, r)
            }
            (StaticIndex(l, l_name, l_pos), StaticIndex(r, r_name, r_pos)) => {
                a.text(l_name) == a.text(r_name) && l_pos == r_pos && self.pair(l, r)
            }
            (New(l0, l), New(r0, r)) => {
                let (l, r) = (l.unwrap_or(a.empty_exprs()), r.unwrap_or(a.empty_exprs()));
                self.list(l, r) && self.pair(l0, r0)
            }
            (Array(l, _), Array(r, _)) => self.list(l, r),
            (OptionalBlock(l, l_identity), OptionalBlock(r, r_identity)) => {
                l_identity == r_identity && self.pair(l, r)
            }
            (CamlBlock(l, l_flag, l_tag), CamlBlock(r, r_flag, r_tag)) => {
                l_flag == r_flag && a.tag(l_tag) == a.tag(r_tag) && self.list(l, r)
            }
            (CamlBlockTag(l, l_name), CamlBlockTag(r, r_name)) => {
                a.text(l_name) == a.text(r_name) && self.pair(l, r)
            }
            (Object(l), Object(r)) => self.properties(l, r),
            (RecordRest(l_fields, l), RecordRest(r_fields, r)) => {
                let (l_fields, r_fields) = (a.rest(l_fields), a.rest(r_fields));
                l_fields.len() == r_fields.len()
                    && l_fields
                        .iter()
                        .zip(r_fields)
                        .all(|(l, r)| l.label == r.label && l.ident == r.ident)
                    && self.pair(l, r)
            }
            (Jsx(l), Jsx(r)) => {
                let (l, r) = (a.jsx(l), a.jsx(r));
                let children = match (l.children, r.children) {
                    (Some(l), Some(r)) => self.list(l, r),
                    (l, r) => l.is_none() && r.is_none(),
                };
                children
                    && l.multi == r.multi
                    && l.fragment == r.fragment
                    && self.properties(l.props, r.props)
                    && self.optional(l.spread, r.spread)
                    && self.optional(l.key, r.key)
                    && self.pair(l.tag, r.tag)
                    && self.pair(l.callee, r.callee)
            }
            (Fun(l), Fun(r)) => {
                let (l, r) = (a.fun(l), a.fun(r));
                l.is_method == r.is_method
                    && l.return_unit == r.return_unit
                    && l.async_ == r.async_
                    && a.ident_slice(l.params) == a.ident_slice(r.params)
                    && l.loop_params.map(|l| a.ident_slice(l))
                        == r.loop_params.map(|r| a.ident_slice(r))
                    && same_text(a, l.directive, r.directive)
                    && self.block(l.body, r.body)
            }
            _ => false,
        }
    }

    /// As [`Work::expression`].
    fn statement(&mut self, l: StmtKind, r: StmtKind) -> bool {
        use StmtKind::*;
        let a = self.a;
        match (l, r) {
            (Debugger, Debugger) => true,
            (Block(l), Block(r)) => self.block(l, r),
            (Exp(l), Exp(r)) | (Return(l), Return(r)) | (Throw(l), Throw(r)) => self.pair(l, r),
            (Continue(l), Continue(r)) | (Break(l), Break(r)) => same_text(a, l, r),
            (Variable(l), Variable(r)) => {
                let (l, r) = (a.var(l), a.var(r));
                l.ident == r.ident
                    && l.property == r.property
                    && l.ident_info.used_stats == r.ident_info.used_stats
                    && self.optional(l.value, r.value)
            }
            (If(l, l_then, l_else), If(r, r_then, r_else)) => {
                self.block(l_else, r_else) && self.block(l_then, r_then) && self.pair(l, r)
            }
            (While(l_label, l, l_body), While(r_label, r, r_body)) => {
                same_text(a, l_label, r_label) && self.block(l_body, r_body) && self.pair(l, r)
            }
            (ForRange(l), ForRange(r)) => {
                let (l, r) = (a.for_range(l), a.for_range(r));
                a.ident(l.ident) == a.ident(r.ident)
                    && l.direction == r.direction
                    && same_text(a, l.label, r.label)
                    && self.block(l.body, r.body)
                    && self.pair(l.end, r.end)
                    && self.optional(l.init, r.init)
            }
            (ForOf(l), ForOf(r)) | (ForAwaitOf(l), ForAwaitOf(r)) => {
                let (l, r) = (a.for_of(l), a.for_of(r));
                a.ident(l.ident) == a.ident(r.ident)
                    && same_text(a, l.label, r.label)
                    && self.block(l.body, r.body)
                    && self.pair(l.iterable, r.iterable)
            }
            (IntSwitch(l, l_cases), IntSwitch(r, r_cases)) => {
                let (l_cases, r_cases) = (a.int_switch(l_cases), a.int_switch(r_cases));
                l_cases.clauses.len() == r_cases.clauses.len()
                    && l_cases
                        .clauses
                        .iter()
                        .zip(&r_cases.clauses)
                        .all(|(l, r)| l.0 == r.0 && self.clause(l.1, r.1))
                    && self.optional_block(l_cases.default, r_cases.default)
                    && self.pair(l, r)
            }
            (StringSwitch(l, l_cases), StringSwitch(r, r_cases)) => {
                let (l_cases, r_cases) = (a.string_switch(l_cases), a.string_switch(r_cases));
                let mut cases = l_cases.clauses.iter().zip(&r_cases.clauses);
                l_cases.clauses.len() == r_cases.clauses.len()
                    && cases
                        .all(|(l, r)| l.tag_type == r.tag_type && self.clause(l.clause, r.clause))
                    && self.optional_block(l_cases.default, r_cases.default)
                    && self.pair(l, r)
            }
            (Try(l), Try(r)) => {
                let (l, r) = (a.try_info(l), a.try_info(r));
                let catch = match (l.catch, r.catch) {
                    (Some((l, l_body)), Some((r, r_body))) => {
                        a.ident(l) == a.ident(r) && self.block(l_body, r_body)
                    }
                    (l, r) => l.is_none() && r.is_none(),
                };
                catch && self.optional_block(l.finally, r.finally) && self.block(l.body, r.body)
            }
            _ => false,
        }
    }
}
