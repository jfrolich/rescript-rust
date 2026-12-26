//! Positions of nodes that are printed in more than one place, and what they
//! cost (THREE_TREES 11.4, "T6y"): a node holds its position and a token gets
//! a row, so a copy is marked where the copy is printed (js_source_map.ml:180
//! leaves a mark out only at the line and column of the one before).
use super::builder::tests::statements::open_lists;
use super::builder::{Builder, J, List, Parameters, S};
use super::builder_copy::{Fresh, Named, Released};
use super::builder_file::File;
use super::builder_program::Case;
use super::builder_shape::Scalar;
use super::raw::{Eats, Moves, Piece, fill};
use super::sourcemap::{Options, Spans};
use super::sourcemap_compare::{compare, decode};
use super::start;
use crate::ident::{Ident, IdentFlags};
use crate::intern::StrIdx;
use crate::js_ir::arena::{
    Expr, ExprKind, FunInfo, JsArena, JsDepsProgram, JsProgram, PropName, StmtKind,
};
use crate::js_ir::source_map::SourceMapMode;
use crate::js_ir::{CallInfo, CallKind, ModulePathResolver};
use crate::lambda::{LamLoc, LamLocTable};
use crate::location::{Location, Position};
use oxc_allocator::Allocator;
use oxc_ast::ast::{Expression, Program};
use std::path::Path;
use std::sync::Arc;

/// `count` positions, each on a line of its own.
fn table(count: i32) -> (Arc<LamLocTable>, Vec<LamLoc>) {
    let mut table = LamLocTable::located(Arc::default());
    let at = |n| Position::new(StrIdx(0), n + 1, n, n);
    let handles = (0..count)
        .map(|n| table.intern(Location::from_positions(at(n), at(n))))
        .collect();
    (Arc::new(table), handles)
}

/// The text of `list`, variable `n` named `v<n>`, and the line of the source
/// with the text at each mark, in order.
fn marks(
    b: &mut Builder<'_>,
    list: List,
    locations: &Arc<LamLocTable>,
) -> (String, Vec<(i64, String)>) {
    let mark = b.stage_mark();
    for index in 0..list.len() {
        let mut statement = b.take(list, index);
        open_lists(b, &mut statement.stmt);
        b.stage(statement);
    }
    let list = b.list(mark);
    let names: Vec<_> = (0..100).map(|n| format!("v{n}")).collect();
    let options = Options {
        target: Path::new("A.js"),
        source: Path::new("missing.res"),
        mode: SourceMapMode::Hidden,
        sources_content: false,
        source_root: "",
        locations: locations.clone(),
    };
    let (text, map) = b
        .print(
            list,
            &File::default(),
            names.iter().map(String::as_str),
            Some(&options),
            None,
        )
        .unwrap();
    let lines: Vec<_> = text.lines().collect();
    let found = decode(&serde_json::from_str(&map.unwrap()).unwrap())
        .into_iter()
        .map(|(line, column, _, source, _)| (source + 1, lines[line][column..].to_string()))
        .collect();
    (text, found)
}

/// A copy binds nothing new here.
struct Same;
impl Fresh for Same {
    fn variable(&mut self, source: u32) -> u32 {
        source
    }
    fn label(&mut self, source: u32) -> u32 {
        source
    }
    fn this(&self, _: u32) -> Option<u32> {
        None
    }
    fn function(&mut self, _: u32, _: Option<u32>) -> u32 {
        unreachable!("no function literal is copied")
    }
    fn enter(&mut self, _: u32) {}
    fn leave(&mut self) {}
    fn site(&mut self, _: Named, _: u32) -> u32 {
        0
    }
    fn wrapped(&mut self) {}
    fn counter(&mut self, _: u32) {}
}

/// `callee(argument)`.
fn call<'a>(b: &mut Builder<'a>, argument: J<'a>) -> J<'a> {
    let (callee, mark) = (b.reference(9, 0), b.mark());
    b.push(argument);
    b.call(callee, mark, 0, false)
}

fn one<'a>(b: &mut Builder<'a>, statements: impl IntoIterator<Item = S<'a>>) -> List {
    let mark = b.stage_mark();
    statements
        .into_iter()
        .for_each(|statement| b.stage(statement));
    b.list(mark)
}

#[test]
fn a_copied_node_is_marked_in_both_places_and_once_in_each() {
    let (locations, at) = table(7);
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    // `v9(v1.f)`, where the statement and the call begin at one token.
    let mut read = b.reference(1, 0);
    b.locate(&mut read, at[2]);
    let mut read = b.dot(read, "f", None, false);
    b.locate(&mut read, at[1]);
    let value = call(&mut b, read);
    let mut statement = b.exp(value);
    b.locate_statement(&mut statement, at[0]);
    // `switch (v2) { case 1: v9(3) }`.
    let mut three = b.int(3);
    b.locate(&mut three, at[6]);
    let mut inner = call(&mut b, three);
    b.locate(&mut inner, at[5]);
    let inner = b.exp(inner);
    let body = one(&mut b, [inner]);
    let body = b.block(body);
    let actions = one(&mut b, [body]);
    let scrutinee = b.reference(2, 0);
    let mut switch = b.switch(
        scrutinee,
        std::iter::once(Case {
            test: Some(Scalar::Int(1)),
            breaks: false,
        }),
        actions,
        0,
        false,
    );
    b.locate_statement(&mut switch, at[3]);
    b.locate_clause(&mut switch, 0, at[4]);
    let first = one(&mut b, [statement, switch]);
    let second = b.copy_list(first, &mut Same);
    let mark = b.stage_mark();
    for list in [first, second] {
        for index in 0..list.len() {
            let statement = b.take(list, index);
            b.stage(statement);
        }
    }
    let both = b.list(mark);
    let (text, marks) = marks(&mut b, both, &locations);
    let marks: Vec<_> = marks
        .iter()
        .map(|(line, text)| (*line, text.as_str()))
        .collect();
    let once = [
        (1, "v9(v1.f);"),
        (2, "v1.f);"),
        (4, "switch (v2) {"),
        (5, "1: v9(3);"),
        (6, "v9(3);"),
        (7, "3);"),
    ];
    assert_eq!(marks, [once, once].concat(), "{text}");
}

/// Parameter 1 gives way to variable 11, parameter 2 to the constant `.1`.
struct Passed<'a>(J<'a>);
impl<'a> Parameters<'a> for Passed<'a> {
    fn replaced(&mut self, b: &mut Builder<'a>, old: &Expression<'a>) -> Option<J<'a>> {
        match b.row(old).payload {
            1 => {
                let mut new = b.reference(11, 0);
                b.keep_position(old, &mut new);
                Some(new)
            }
            2 => Some(b.copy_leaf(&self.0.expr, 0)),
            _ => None,
        }
    }
    fn truth(&mut self, _: &Builder<'a>, _: &Expression<'a>) -> Option<bool> {
        None
    }
    fn released(&mut self, _: Released) {}
}

/// js_pass_tailcall_inline.ml, `substitute_arguments`: a variable stands at
/// the reference it replaces, and a constant keeps where it was written, in
/// each place it is put.
#[test]
fn what_replaces_a_parameter_is_marked_in_each_place() {
    let (locations, at) = table(6);
    let allocator = Allocator::default();
    let mut b = Builder::new(&allocator);
    let mut constant = b.int(5);
    b.locate(&mut constant, at[5]);
    let mut passed = Passed(constant);
    let mark = b.stage_mark();
    for (index, parameter) in [1, 1, 2, 2].into_iter().enumerate() {
        let mut reference = b.reference(parameter, 0);
        b.locate(&mut reference, at[index]);
        assert_eq!(b.position(&reference.expr), Some(at[index]));
        let value = call(&mut b, reference);
        let mut statement = b.exp(value);
        assert_eq!(b.position_of(&statement), None);
        assert_eq!(b.substitute_parameters(&mut statement, &mut passed), 1);
        b.stage(statement);
    }
    let list = b.list(mark);
    let (text, marks) = marks(&mut b, list, &locations);
    let marks: Vec<_> = marks
        .iter()
        .map(|(line, text)| (*line, text.as_str()))
        .collect();
    assert_eq!(
        marks,
        [(1, "v11);"), (2, "v11);"), (6, "5);"), (6, "5);")],
        "{text}"
    );
}

/// Without a source map a position is not printed, and still tells two nodes
/// apart.
#[test]
fn positions_do_not_change_a_text_without_a_source_map() {
    let (_, at) = table(3);
    let text = |located: bool| {
        let allocator = Allocator::default();
        let mut b = Builder::new(&allocator);
        let mut value = b.reference(1, 0);
        if located {
            b.locate(&mut value, at[2]);
        }
        let mut value = call(&mut b, value);
        if located {
            b.locate(&mut value, at[1]);
        }
        let mut statement = b.exp(value);
        if located {
            b.locate_statement(&mut statement, at[0]);
        }
        let list = one(&mut b, [statement]);
        let names: Vec<_> = (0..10).map(|n| format!("v{n}")).collect();
        b.print(
            list,
            &File::default(),
            names.iter().map(String::as_str),
            None,
            None,
        )
        .unwrap()
    };
    assert_eq!(text(true), text(false));
}

/// The program of `form` with `n` located nodes.
fn wide<'a>(b: &mut Builder<'a>, form: &str, n: usize, at: &[LamLoc]) -> Program<'a> {
    let located = |b: &mut Builder<'a>, mut value: J<'a>, n: usize| {
        b.locate(&mut value, at[n % at.len()]);
        value
    };
    let list = match form {
        "statements" => {
            let mark = b.stage_mark();
            for n in 0..n {
                let value = b.reference(1, 0);
                let value = located(b, value, n);
                let mut statement = b.exp(value);
                b.locate_statement(&mut statement, at[(n + 1) % at.len()]);
                b.stage(statement);
            }
            b.list(mark)
        }
        "arguments" => {
            let (callee, mark) = (b.reference(9, 0), b.mark());
            for n in 0..n {
                let value = b.reference(1, 0);
                let value = located(b, value, n);
                b.push(value);
            }
            let value = b.call(callee, mark, 0, false);
            let statement = b.exp(value);
            one(b, [statement])
        }
        _ => {
            let mut value = b.reference(1, 0);
            for n in 0..n {
                value = match form {
                    "one token" => b.dot(value, "f", None, false),
                    "nested" => call(b, value),
                    _ => unreachable!(),
                };
                value = located(b, value, n);
            }
            let statement = b.exp(value);
            one(b, [statement])
        }
    };
    b.program(list, &File::default(), &mut String::new(), None)
}

/// One step per node and one per token, however the nodes lie, and storage
/// only for the rows and for the longest chain, which grow by doubling.
#[test]
fn placing_costs_its_nodes() {
    fn run() {
        for (form, each) in [
            ("statements", 3),
            ("arguments", 2),
            ("one token", 1),
            ("nested", 3),
        ] {
            let (locations, at) = table(50);
            let [small, large] = [1_000, 10_000].map(|n| {
                let allocator = Allocator::default();
                let mut b = Builder::new(&allocator);
                let mut program = wide(&mut b, form, n, &at);
                let mut spans = Spans::new(locations.clone(), Path::new("missing.res"));
                let allocations =
                    allocation_counter::measure(|| start::placed(&mut program, &mut spans, &b));
                assert!(allocations.count_total <= 40, "{form}: {allocations:?}");
                // Two vectors of 4 and 8 bytes a node, and the chain of 8.
                assert!(
                    allocations.bytes_max <= 96 * n as u64 + 1_024,
                    "{form}: {allocations:?}"
                );
                spans.steps
            });
            assert_eq!(large - small, 9_000 * each, "{form}: {small}, {large}");
        }
    }
    std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}

/// The tokens around `n` pieces of raw JavaScript, all on one line or each on
/// its own: one step per token and per piece.
#[test]
fn shifting_around_raw_javascript_costs_its_pieces_and_tokens() {
    let piece = Piece {
        text: "raw()",
        before: "(",
        after: ")",
        eats: Eats::Nothing,
    };
    for separator in [", ", ",\n"] {
        let [small, large] = [1_000usize, 10_000].map(|n| {
            let part = |at: usize| format!("x, \u{7}{at}${separator}");
            let code: String = (0..n).map(part).collect();
            let (mut moves, mut seen) = (Moves::default(), vec![false; n]);
            let mut output = String::with_capacity(code.len() * 3);
            let allocations = allocation_counter::measure(|| {
                fill(
                    &code,
                    "\u{7}",
                    |_| piece,
                    &mut seen,
                    &mut output,
                    None,
                    Some(&mut moves),
                )
            });
            assert!(allocations.count_total <= 20, "{allocations:?}");
            // The `x` before each piece, in the text of codegen and in the file.
            let find = |text: &str| -> Vec<_> {
                text.split('\n')
                    .enumerate()
                    .flat_map(|(line, text)| {
                        text.match_indices('x')
                            .map(|(at, _)| (line, at))
                            .collect::<Vec<_>>()
                    })
                    .collect()
            };
            let (from, to) = (find(&code), find(&output));
            assert_eq!((from.len(), to.len()), (n, n));
            let allocations = allocation_counter::measure(|| {
                assert!(
                    from.iter()
                        .zip(&to)
                        .all(|(from, to)| moves.moved(*from) == *to)
                )
            });
            assert_eq!(allocations.count_total, 0);
            moves.steps
        });
        assert_eq!((small, large), (2 * 1_000 - 1, 2 * 10_000 - 1));
    }
}

/// The marks of `value` thrown, which are those of the printer in use.
fn marks_as_in_use(
    mut a: JsArena,
    value: Expr,
    locations: &Arc<LamLocTable>,
) -> Vec<(i64, String)> {
    let statement = a.stmt(StmtKind::Throw(value));
    let program = JsDepsProgram {
        program: JsProgram::new_in(vec![statement], vec![], a),
        modules: vec![],
        side_effect: None,
    };
    let resolver =
        ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    let options = Options {
        target: Path::new("A.js"),
        source: Path::new("missing.res"),
        mode: SourceMapMode::Hidden,
        sources_content: false,
        source_root: "",
        locations: locations.clone(),
    };
    let (legacy, legacy_map) = crate::js_ir::print_deps_program_with_source_map(
        &program,
        Some(&resolver),
        &[],
        false,
        false,
        false,
        options.target,
        options.source,
        options.mode,
        options.sources_content,
        options.source_root,
        options.locations.clone(),
    );
    let (text, map) = super::emit_with_source_map(
        &program,
        &resolver,
        &[],
        false,
        false,
        false,
        &options,
        None,
    )
    .unwrap();
    let (legacy_map, map) = (legacy_map.unwrap(), map.unwrap());
    let found = compare([&legacy, &legacy_map], [&text, &map]).unwrap();
    assert!(
        found.wrong.is_empty() && found.joined.is_empty(),
        "{found:?}\n{legacy}\n{text}"
    );
    let lines: Vec<_> = text.lines().collect();
    decode(&serde_json::from_str(&map).unwrap())
        .into_iter()
        .map(|(line, column, _, source, _)| (source + 1, lines[line][column..].to_string()))
        .collect()
}

fn var(a: &mut JsArena, stamp: i32) -> Expr {
    let id = Ident::new(format!("v{stamp}").as_str(), stamp, IdentFlags::NONE);
    let id = a.ident_id(id);
    a.expr(ExprKind::Var(id))
}

/// `callee(argument)`, a full call of a ReScript function.
fn full_call(a: &mut JsArena, callee: i32, argument: Expr) -> Expr {
    let (callee, arguments) = (var(a, callee), a.expr_list(&[argument]));
    let info = a.call_id(CallInfo {
        kind: CallKind::MlCall,
        ..CallInfo::default()
    });
    a.expr(ExprKind::Call(callee, arguments, info))
}

/// js_dump.ml:564: the comment comes before the position.
#[test]
fn a_pure_call_is_marked_behind_its_comment() {
    let (locations, at) = table(1);
    let mut a = JsArena::new();
    let argument = var(&mut a, 1);
    let call = full_call(&mut a, 2, argument);
    let call = a.with_expr_comment(call, Some("@__PURE__"));
    let call = a.with_expr_loc(call, Some(at[0]));
    let call = full_call(&mut a, 3, call);
    let marks = marks_as_in_use(a, call, &locations);
    assert_eq!(marks, [(1, "v2(v1));".to_string())]);
}

/// js_dump.ml:598: a comma in a comma has no parentheses, and is marked where
/// its first part begins.
#[test]
fn a_comma_in_a_comma_is_marked_at_its_first_part() {
    let (locations, at) = table(2);
    let mut a = JsArena::new();
    let [one, two, three] = [1, 2, 3].map(|stamp| {
        let argument = var(&mut a, stamp);
        full_call(&mut a, 9, argument)
    });
    let inner = a.expr(ExprKind::Seq(two, three));
    let inner = a.with_expr_loc(inner, Some(at[1]));
    let outer = a.expr(ExprKind::Seq(one, inner));
    let outer = a.with_expr_loc(outer, Some(at[0]));
    let marks = marks_as_in_use(a, outer, &locations);
    let marks: Vec<_> = marks
        .iter()
        .map(|(line, text)| (*line, text.as_str()))
        .collect();
    assert_eq!(
        marks,
        [(1, "v9(v1), v9(v2), v9(v3);"), (2, "v9(v2), v9(v3);")]
    );
}

/// js_dump.ml:1146 writes a property that is a variable by name, without its
/// position; a function that is reduced to the variable it calls has one
/// (js_dump.ml:384).
#[test]
fn a_property_that_is_a_reduced_function_is_marked_and_a_variable_is_not() {
    let (locations, at) = table(2);
    let mut a = JsArena::new();
    let argument = var(&mut a, 1);
    let call = full_call(&mut a, 2, argument);
    let returned = a.stmt(StmtKind::Return(call));
    let params = a.ident_list(&[Ident::new("v1", 1, IdentFlags::NONE)]);
    let body = a.stmt_list(&[returned]);
    let function = a.fun_id(FunInfo {
        is_method: false,
        params,
        loop_params: None,
        body,
        return_unit: false,
        async_: false,
        directive: None,
    });
    let function = a.expr(ExprKind::Fun(function));
    let function = a.with_expr_loc(function, Some(at[0]));
    let variable = var(&mut a, 3);
    let variable = a.with_expr_loc(variable, Some(at[1]));
    let [f, g] = ["f", "g"].map(|name| PropName::Lit(a.str(name)));
    let properties = a.prop_list(&[(f, function), (g, variable)]);
    let object = a.expr(ExprKind::Object(properties));
    let marks = marks_as_in_use(a, object, &locations);
    assert_eq!(marks.len(), 1, "{marks:?}");
    assert!(marks[0].0 == 1 && marks[0].1.starts_with("v2"), "{marks:?}");
}
