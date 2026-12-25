//! Prototype for T6y: where a node begins, from the first token oxc_codegen maps.
use oxc_ast::ast::*;
use oxc_syntax::operator::LogicalOperator;
use oxc_syntax::precedence::{GetPrecedence, Precedence};

/// The operator an expression is the left operand of (`BinaryExpressionVisitor`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeftOf {
    None,
    Binary,
    Logical(Precedence),
}

/// What the place of an expression says about the parentheses around it.
#[derive(Clone, Copy, Debug)]
pub struct Place {
    pub precedence: Precedence,
    pub left_of: LeftOf,
    pub forbid_call: bool,
    pub forbid_in: bool,
    /// Nothing is written yet of the statement or of the body of the arrow.
    pub statement: bool,
    pub arrow: bool,
    /// It is the whole first statement of a body, where a string is a directive.
    pub directive: bool,
}
impl Place {
    pub const fn at(precedence: Precedence) -> Self {
        Place { precedence, left_of: LeftOf::None, forbid_call: false, forbid_in: false, statement: false, arrow: false, directive: false }
    }
}

/// Whether `expr` is `&&` or `||`, which `??` takes in parentheses only.
fn mixes_with_coalesce(expr: &Expression<'_>) -> bool {
    matches!(expr.without_parentheses(), Expression::LogicalExpression(e) if e.operator != LogicalOperator::Coalesce)
}

impl Place {
    /// The right operand of `??`: the one place that depends on what is in it.
    pub fn right_of_coalesce(expr: &Expression<'_>) -> Self {
        Place::at(if mixes_with_coalesce(expr) { Precedence::Prefix } else { Precedence::NullishCoalescing })
    }
}

/// The bytes before the first token of `expr` that is mapped, and what is
/// first in it when it has no token of its own there.
pub fn step<'s, 'a>(expr: &'s Expression<'a>, place: Place) -> (u32, Option<(&'s Expression<'a>, Place)>) {
    let Place { precedence, forbid_call, forbid_in, .. } = place;
    // After a parenthesis nothing is at the start any more.
    let into = |wrap: bool, next: Precedence, forbid_call: bool, forbid_in: bool| Place {
        precedence: next, left_of: LeftOf::None, forbid_call, forbid_in, directive: false,
        statement: place.statement && !wrap, arrow: place.arrow && !wrap,
    };
    let own = |wrap: bool| (u32::from(wrap), None);
    match expr {
        Expression::ParenthesizedExpression(e) => (0, Some((&e.expression, place))),
        Expression::StaticMemberExpression(e) => (0, Some((&e.object, into(false, Precedence::Postfix, forbid_call, false)))),
        Expression::ComputedMemberExpression(e) => (0, Some((&e.object, into(false, Precedence::Postfix, forbid_call, false)))),
        Expression::TaggedTemplateExpression(e) => (0, Some((&e.tag, into(false, Precedence::Postfix, forbid_call, false)))),
        Expression::CallExpression(e) => {
            let wrap = precedence >= Precedence::New || forbid_call || e.pure && precedence >= Precedence::Postfix;
            // A pure call has the mapping of its comment.
            if e.pure { return own(wrap); }
            let mut next = into(wrap, Precedence::Postfix, false, false);
            // gen.rs:1624: the start of a statement moves over the parenthesis.
            next.statement = place.statement;
            (u32::from(wrap), Some((&e.callee, next)))
        }
        Expression::BinaryExpression(e) => {
            let own_precedence = e.operator.precedence();
            let wrap = precedence >= own_precedence && place.left_of != LeftOf::Logical(precedence) || e.operator == BinaryOperator::In && forbid_in;
            let mut left = if own_precedence.is_right_associative() { own_precedence } else { e.operator.lower_precedence() };
            if e.operator == BinaryOperator::Exponential
                && matches!(e.left.without_parentheses(), Expression::UnaryExpression(_) | Expression::AwaitExpression(_) | Expression::NumericLiteral(_) | Expression::BigIntLiteral(_))
            { left = Precedence::Call; }
            let mut next = into(wrap, left, forbid_call, forbid_in && !wrap);
            next.left_of = LeftOf::Binary;
            (u32::from(wrap), Some((&e.left, next)))
        }
        Expression::LogicalExpression(e) => {
            let own_precedence = e.operator.precedence();
            // Left of a binary operator the parentheses are there without need too.
            let wrap = precedence >= own_precedence && match place.left_of {
                LeftOf::None => own_precedence != precedence,
                LeftOf::Binary => true,
                LeftOf::Logical(outer) => outer != precedence,
            };
            let mut left = e.operator.lower_precedence();
            if e.operator == LogicalOperator::Coalesce && mixes_with_coalesce(&e.left) { left = Precedence::Prefix; }
            let mut next = into(wrap, left, forbid_call, forbid_in && !wrap);
            next.left_of = LeftOf::Logical(own_precedence);
            (u32::from(wrap), Some((&e.left, next)))
        }
        Expression::ConditionalExpression(e) => {
            let wrap = precedence >= Precedence::Conditional;
            (u32::from(wrap), Some((&e.test, into(wrap, Precedence::Conditional, false, forbid_in && !wrap))))
        }
        Expression::SequenceExpression(e) => {
            let wrap = precedence >= Precedence::Comma;
            (u32::from(wrap), Some((&e.expressions[0], into(wrap, Precedence::Lowest, false, forbid_in))))
        }
        Expression::ArrowFunctionExpression(e) => {
            let wrap = precedence >= Precedence::Assign || e.pife;
            if e.r#async { return own(wrap); }
            // No token of its own: the first parameter's, behind `(`, or that
            // of the body, behind `() => `.
            if !e.params.items.is_empty() || e.params.rest.is_some() { return (u32::from(wrap) + 1, None); }
            let body = match &e.body {
                ArrowFunctionBody::FunctionBody(_) => None,
                body => Some((body.to_expression(), Place { arrow: true, forbid_call, forbid_in: forbid_in && !wrap, ..Place::at(Precedence::Comma) })),
            };
            (u32::from(wrap) + 6, body)
        }
        Expression::FunctionExpression(e) => own(place.statement || e.pife),
        Expression::ObjectExpression(_) => own(place.statement || place.arrow),
        Expression::AssignmentExpression(_) => own(precedence >= Precedence::Assign),
        Expression::UpdateExpression(e) => own(precedence >= e.precedence()),
        Expression::UnaryExpression(e) => own(precedence >= e.precedence()),
        Expression::AwaitExpression(e) => own(precedence >= e.precedence()),
        Expression::NewExpression(e) => own(precedence >= e.precedence() || e.pure && precedence >= Precedence::Postfix),
        Expression::StringLiteral(_) => own(place.directive),
        _ => own(false),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use oxc_allocator::{Allocator, CloneIn};
    use oxc_codegen::{Codegen, CodegenOptions};
    use oxc_parser::Parser;
    use oxc_span::{SPAN, SourceType};

    /// Texts with a hole `Q` for what stands first in them.
    const KINDS: &[&str] = &[
        "Q", "Q.p", "Q[0]", "Q(1)", "Q`t`", "Q + 1", "Q - 1", "Q * 2", "Q ** 2", "Q | 0", "Q in o", "Q === 1", "Q < 1",
        "Q && z", "Q || z", "Q ?? z", "Q ? 1 : 2", "(Q, 1)", "x => 1", "(x, y) => ({})", "async x => 1", "() => {}", "() => Q",
        "function () {}", "async function () {}", "{}", "{a: 1}", "[1]", "x = 1", "x.y = 1", "x++", "++x", "-x", "!x", "typeof x", "delete x.y", "void 0", "await x",
        "new K()", "new K.L(1)", "1", "-1", "1.5", "'s'", "`t`", "null", "true", "this", "3n", "-3n",
        "/* @__PURE__ */ Q(1)", "<div/>", "<M.N/>", "<></>",
    ];
    /// Every place an expression of the builder stands in.
    const PLACES: &[(&str, Place)] = &{
        use Precedence::*;
        let a = Place::at;
        [
            ("Q;", Place { statement: true, directive: true, ..a(Lowest) }), ("v; Q;", Place { statement: true, ..a(Lowest) }), ("x => Q;", Place { arrow: true, ..a(Comma) }),
            ("async () => { return Q; };", a(Lowest)), ("let v = Q;", a(Comma)), ("if (Q) {}", a(Lowest)), ("throw Q;", a(Lowest)),
            ("while (Q) {}", a(Lowest)), ("switch (Q) {}", a(Lowest)), ("switch (1) { case Q: }", a(Lowest)),
            ("for (const v of Q) {}", a(Comma)), ("for (let i = Q; i < 1; ++i) {}", Place { forbid_in: true, ..a(Comma) }),
            ("for (let i = 0; Q; ++i) {}", a(Lowest)),
            ("for (let i = v + Q; i < 1; ++i) {}", Place { forbid_in: true, ..a(Add) }),
            ("for (let i = v ? 1 : Q; i < 1; ++i) {}", Place { forbid_in: true, ..a(Yield) }),
            ("for (let i = f(Q); i < 1; ++i) {}", a(Comma)), ("if (v) {} else if (Q) {}", a(Lowest)),
            ("f(Q);", a(Comma)), ("f(...Q);", a(Comma)), ("new K(Q);", a(Comma)), ("new Q(1);", Place { forbid_call: true, ..a(New) }),
            ("[Q];", a(Comma)), ("[...Q];", a(Comma)), ("v = {p: Q};", a(Comma)), ("v = {...Q};", a(Comma)), ("v = {[Q]: 1};", a(Comma)),
            ("v = Q;", a(Comma)), ("v[Q];", a(Lowest)), ("(v, Q);", a(Lowest)),
            ("v = Q.p;", a(Postfix)), ("v = Q[0];", a(Postfix)), ("v = Q(1);", a(Postfix)), ("v = Q`t`;", a(Postfix)),
            ("!Q;", a(Exponentiation)), ("-Q;", a(Exponentiation)), ("typeof Q;", a(Exponentiation)), ("await Q;", a(Exponentiation)),
            ("v ? Q : 1;", a(Yield)), ("v ? 1 : Q;", a(Yield)), ("v = Q ? 1 : 2;", a(Conditional)),
            ("v + Q;", a(Add)), ("v - Q;", a(Add)), ("v * Q;", a(Multiply)), ("v | Q;", a(BitwiseOr)), ("v === Q;", a(Equals)), ("v < Q;", a(Compare)),
            ("v && Q;", a(LogicalAnd)), ("v || Q;", a(LogicalOr)), ("v ?? Q;", a(NullishCoalescing)), ("`a${Q}`;", a(Lowest)),
            ("<div>{Q}</div>;", a(Lowest)), ("<div a={Q}/>;", a(Lowest)), ("<div {...Q}/>;", a(Comma)),
        ]
    };

    fn parse<'a>(al: &'a Allocator, text: &str) -> Program<'a> {
        let parsed = Parser::new(al, al.alloc_str(text), SourceType::jsx()).parse();
        assert!(parsed.diagnostics.is_empty(), "{text}: {:?}", parsed.diagnostics);
        parsed.program
    }
    fn expression<'a>(al: &'a Allocator, text: &str) -> Expression<'a> {
        let program = parse(al, &format!("async () => {{ v = ({text}) }}"));
        let mut found = Find(None);
        found.first_assignment(program, al);
        found.0.unwrap()
    }
    struct Find<'a>(Option<Expression<'a>>);
    impl<'a> Find<'a> {
        fn first_assignment(&mut self, program: Program<'a>, al: &'a Allocator) {
            let Statement::ExpressionStatement(s) = &program.body[0] else { panic!() };
            let Expression::ArrowFunctionExpression(f) = &s.expression else { panic!() };
            let ArrowFunctionBody::FunctionBody(b) = &f.body else { panic!() };
            let Statement::ExpressionStatement(s) = &b.statements[0] else { panic!() };
            let Expression::AssignmentExpression(e) = &s.expression else { panic!() };
            self.0 = Some(e.right.without_parentheses().clone_in(al));
        }
    }
    /// Takes every span away, and puts `with` where `Q` is.
    struct Put<'a, 'b> { al: &'a Allocator, with: Option<&'b Expression<'a>>, leaf: bool }
    impl<'a> oxc_ast_visit::VisitMut<'a> for Put<'a, '_> {
        fn visit_span(&mut self, span: &mut oxc_span::Span) { *span = SPAN; }
        fn visit_expression(&mut self, e: &mut Expression<'a>) {
            if matches!(e, Expression::Identifier(id) if id.name == "Q") {
                match self.with { Some(with) => *e = with.clone_in(self.al), None if self.leaf => *oxc_span::GetSpanMut::span_mut(e) = oxc_span::Span::new(0, 2), None => {} }
            } else { oxc_ast_visit::walk_mut::walk_expression(self, e) }
        }
    }
    /// Takes every span away, those of the identifiers `Q` as well.
    struct Clear;
    impl oxc_ast_visit::VisitMut<'_> for Clear {
        fn visit_span(&mut self, span: &mut oxc_span::Span) { *span = SPAN; }
    }
    /// Gives the first node of `expr` that is not itself behind another the
    /// position of a `Q`.
    fn locate_first(expr: &mut Expression<'_>) {
        match expr {
            Expression::ParenthesizedExpression(e) => locate_first(&mut e.expression),
            Expression::StaticMemberExpression(e) => locate_first(&mut e.object),
            Expression::ComputedMemberExpression(e) => locate_first(&mut e.object),
            Expression::TaggedTemplateExpression(e) => locate_first(&mut e.tag),
            Expression::CallExpression(e) if !e.pure => locate_first(&mut e.callee),
            Expression::BinaryExpression(e) => locate_first(&mut e.left),
            Expression::LogicalExpression(e) => locate_first(&mut e.left),
            Expression::ConditionalExpression(e) => locate_first(&mut e.test),
            Expression::SequenceExpression(e) => locate_first(&mut e.expressions[0]),
            Expression::ArrowFunctionExpression(e) if !e.r#async => {
                if let Some(first) = e.params.items.first_mut() { return first.span = oxc_span::Span::new(0, 2); }
                match &mut e.body {
                    ArrowFunctionBody::FunctionBody(body) => body.span = oxc_span::Span::new(0, 2),
                    body => locate_first(body.to_expression_mut()),
                }
            }
            // An element is mapped by its opening tag.
            Expression::JSXElement(e) => e.opening_element.span = oxc_span::Span::new(0, 2),
            Expression::JSXFragment(e) => e.opening_fragment.span = oxc_span::Span::new(0, 2),
            _ => *oxc_span::GetSpanMut::span_mut(expr) = oxc_span::Span::new(0, 2),
        }
    }
    fn print(program: &Program<'_>) -> (String, Vec<(u32, u32)>) {
        let out = Codegen::new().with_options(CodegenOptions { source_map_path: Some("a".into()), ..crate::emit::program::codegen_options() }).build(program);
        let tokens = out.map.unwrap().get_tokens().filter(|t| t.get_src_col() == 0).map(|t| (t.get_dst_line(), t.get_dst_col())).collect();
        (out.code, tokens)
    }
    fn offset(text: &str, (line, column): (u32, u32)) -> usize {
        text.split_inclusive('\n').take(line as usize).map(str::len).sum::<usize>() + column as usize
    }

    #[test]
    fn the_start_of_a_node_is_known_from_its_first_token() { check(false); }

    /// The same with three nodes in each other: a million texts, some minutes.
    #[test]
    #[ignore = "a million texts"]
    fn the_start_of_a_node_is_known_from_its_first_token_three_deep() { check(true); }

    fn check(deep: bool) {
        use oxc_ast_visit::VisitMut;
        let (mut checked, mut wrong) = (0, Vec::new());
        for (place_text, place) in PLACES {
            for outer in KINDS { for middle in KINDS { for inner in KINDS {
                if !outer.contains('Q') && (*middle != "Q" || *inner != "Q") || (!deep || !middle.contains('Q')) && *inner != "Q" { continue; }
                let al = Allocator::default();
                // The nodes are nested as trees, so every parenthesis is codegen's.
                let mut value = expression(&al, outer);
                Put { al: &al, with: Some(&expression(&al, middle)), leaf: false }.visit_expression(&mut value);
                Put { al: &al, with: Some(&expression(&al, inner)), leaf: false }.visit_expression(&mut value);
                Clear.visit_expression(&mut value);
                let mut program = parse(&al, place_text);
                program.source_text = "  \n";
                program.comments.clear();
                Put { al: &al, with: None, leaf: true }.visit_program(&mut program);
                let (text, tokens) = print(&program);
                assert_eq!(tokens.len(), 1, "{text}");
                let start = offset(&text, tokens[0]);
                // The first token of the value, by the rule.
                let (mut expr, mut at, mut before) = (&value, if *place_text == "v ?? Q;" { Place::right_of_coalesce(&value) } else { *place }, 0);
                loop {
                    let (bytes, next) = step(expr, at);
                    before += bytes as usize;
                    match next { Some((e, p)) => (expr, at) = (e, p), None => break }
                }
                // Its text without the parentheses, and where it stands.
                let mut located = value.clone_in(&al);
                locate_first(&mut located);
                Put { al: &al, with: Some(&located), leaf: false }.visit_program(&mut program);
                let (printed, tokens) = print(&program);
                // `- -x` has a space, which is before the node.
                let space = usize::from(*place_text == "-Q;" && printed[start..].starts_with(' '));
                let token: Vec<_> = tokens.iter().map(|t| offset(&printed, *t)).collect();
                checked += 1;
                if (token != [start + space + before] || printed[..start] != text[..start]) && wrong.len() < 40 {
                    wrong.push(format!("{place_text}  {outer} / {middle} / {inner}: token {token:?}, not {start}+{space}+{before} in {printed:?}"));
                }
            }}}
        }
        println!("checked {checked}");
        assert!(wrong.is_empty(), "{checked} checked\n{}", wrong.join("\n"));
    }
}
