//! The file of a unit against the legacy printer and the OCaml compiler
//! (THREE_TREES 11.4, "T6d: statements, functions, JSX and the program" and
//! "The opt-in printer on the builder"): the walk of the JS IR, the seal
//! and the text.
use super::super::build::tests::copied;
use super::super::program::{FileOptions, Worker, emit};
use super::super::{PrinterMode, PrinterStats, sourcemap_compare};
use crate::driver::{CompilerOptions, compile_source_to_js_with_options};
use crate::ident::Ident;
use crate::js_ir::arena::{Expr, ExprKind, JsArena, JsDepsProgram, JsProgram, PropName, Stmt, StmtKind};
use crate::js_ir::op::Kind as Module;
use crate::js_ir::{ModuleFormat, ModulePathResolver};
use js_reformat::{ReformatOptions, reformat};
use std::sync::Arc;

/// The file of `program` from a copy of its unit, by a worker of its own.
pub(in crate::emit) fn built(program: &JsDepsProgram, resolver: &ModulePathResolver, options: FileOptions) -> String {
    Worker::default().emit(program, resolver, &[], options, None, None, copied).unwrap().0
}

/// The legacy printer's text of the file of `program`.
pub(in crate::emit) fn legacy_text(
    program: &JsDepsProgram,
    resolver: &ModulePathResolver,
    directives: &[String],
    options: FileOptions,
) -> String {
    let FileOptions { debug, jsx_preserve, header } = options;
    crate::js_ir::program_printer::print_deps_program_with_directives_and_options(
        program,
        Some(resolver),
        directives,
        debug,
        jsx_preserve,
        header,
    )
}

/// `text` as `reformat` writes it; `Err` when it is no JavaScript.
pub(in crate::emit) fn reformatted(text: &str) -> std::result::Result<String, String> {
    reformat(text, ReformatOptions { split_file: true, drop_decoration_comments: true, ..Default::default() })
}

/// The text of the opt-in printer, which is that of the legacy printer after
/// `reformat`.
fn agreed(program: &JsDepsProgram, resolver: &ModulePathResolver, options: FileOptions) -> String {
    let (text, _) = emit(program, resolver, &[], options, None, None).unwrap();
    assert_eq!(reformatted(&text), reformatted(&legacy_text(program, resolver, &[], options)));
    text
}

/// The file of `statements` in both module formats ([`agreed`]).
fn statements_agreed(statements: Vec<Stmt>, a: JsArena, jsx_preserve: bool) -> [String; 2] {
    let program = JsDepsProgram { program: JsProgram::new_in(statements, vec![], a), modules: vec![], side_effect: None };
    [ModuleFormat::EsModule, ModuleFormat::CommonJs].map(|format| {
        let resolver = ModulePathResolver::from_compile_options(None, None, Some(format), None, None, None, false);
        agreed(&program, &resolver, FileOptions { debug: false, jsx_preserve, header: false })
    })
}

/// `source` compiled with the legacy printer and with the opt-in one, which
/// writes it.
fn compiled(source: &str, name: &str, options: &CompilerOptions) -> [String; 2] {
    let stats = Arc::new(PrinterStats::default());
    let texts = [PrinterMode::Legacy, PrinterMode::Oxc(stats.clone())].map(|js_printer| {
        let options = CompilerOptions { js_printer, nopervasives: true, ..options.clone() };
        compile_source_to_js_with_options(source, name, &options).unwrap()
    });
    let coverage = stats.snapshot();
    assert_eq!((coverage.supported, coverage.unsupported.len()), (1, 0), "{:?}", coverage.unsupported);
    texts
}

/// Raw JavaScript as a statement, and the literal of a bigint case.
#[test]
fn raw_statements_and_bigint_cases_are_those_of_the_legacy_printer() {
    use crate::ident::IdentFlags;
    use crate::js_ir::arena::{Clause, StringClauseInfo, StringSwitchInfo};
    use crate::js_ir::JsRawInfo;
    use crate::lambda::SwitchCaseTag;
    fn raw(a: &mut JsArena, code: &str, is_stmt: bool) -> Expr {
        let raw = a.raw_id(JsRawInfo { code: code.into(), is_stmt });
        a.expr(ExprKind::RawJsCode(raw))
    }
    fn var(a: &mut JsArena, name: &str) -> Expr {
        let id = a.ident_id(Ident::new(name, 0, IdentFlags::JS));
        a.expr(ExprKind::Var(id))
    }

    // Raw JavaScript as a statement: a literal prints its comment or nothing.
    for (code, is_stmt) in [
        ("12", false),
        ("/* c */ 12", false),
        ("// c\n12", false),
        ("\"text\"", false),
        ("a + b", false),
        ("name", false),
        ("function f() {}", false),
        ("x => x", false),
        ("x();\n  y()", true),
    ] {
        let mut a = JsArena::default();
        let (raw, name) = (raw(&mut a, code, is_stmt), var(&mut a, "name"));
        let new = a.expr(ExprKind::New(name, None));
        let statements = vec![a.stmt(StmtKind::Exp(new)), a.stmt(StmtKind::Exp(raw)), a.stmt(StmtKind::Exp(new))];
        statements_agreed(statements, a, false);
    }

    // A bigint case with separators or zeros in front, which it writes too.
    for digits in ["1_000", "-1_000", "007", "0"] {
        let mut a = JsArena::default();
        let scrutinee = var(&mut a, "n");
        let clause = Clause { body: a.stmt_list(&[]), should_break: true, comment: None, source_loc: None };
        let clauses = vec![StringClauseInfo { tag_type: SwitchCaseTag::BigInt(digits.into()), clause }];
        let switch = a.string_switch_id(StringSwitchInfo { clauses, default: None });
        let statements = vec![a.stmt(StmtKind::StringSwitch(scrutinee, switch))];
        statements_agreed(statements, a, false);
    }
}

/// "Forms where OCaml's program does not run" (THREE_TREES), 3 and 6: every
/// printer writes the program that was meant.
#[test]
fn where_ocaml_writes_no_javascript_every_printer_does() {
    for (source, expected) in [
        ("let f = (g, n) => for i in {g(); 1} to n { g() }", "for (let i = (g(), 1); i <= n; ++i) {"),
        ("let f = (g, n) => for i in {g(); n} to 3 { g() }", "for (let i = (g(), n); i <= 3; ++i) {"),
        ("let f = (g, n) => for i in {g(); 9} downto 0 { n(i) }", "for (let i = (g(), 9); i >= 0; --i) {"),
        ("let f = (g, h) => h(() => Some({g(); 1}))", "return h(() => (g(), 1));"),
    ] {
        for text in compiled(source, "Form.res", &CompilerOptions::default()) {
            assert!(text.contains(expected), "{text}");
        }
    }
}

/// The forms for which OCaml's text is not used, from source: all printers
/// write the first ones alike, and the legacy printer writes OCaml's text for
/// the others.
#[test]
fn where_the_builder_departs_from_ocaml_s_text() {
    const EXTERNALS: &str = "external num: unit => int = \"num\"\nexternal use: 'a => unit = \"use\"\n\
        external ignore: 'a => unit = \"%ignore\"\nexternal pow: (float, float) => float = \"%pow\"\n\
        external neg: float => float = \"%negfloat\"\nexternal subf: (float, float) => float = \"%subfloat\"\n\
        external isTrue: float => bool = \"%identity\"\nexternal not: bool => bool = \"%boolnot\"\n\
        external typeof: 'a => string = \"%typeof\"\n";
    let forms = [
        // "Forms where OCaml's program does not run".
        ("let f = () => use(() => Some({ignore(num()); num()}))", None, "use(() => (num(), num()));"),
        ("let f = () => { ignore(Some({\"a\": num(), \"b\": num()})); num() }", None, "({ a: num(), b: num() });"),
        ("let f = (x, y) => neg(pow(x, y))", None, "return -(x ** y);"),
        ("let f = (x, y) => subf(0., pow(x, y))", None, "return -(x ** y);"),
        ("let f = (x, y) => not(isTrue(pow(x, y)))", None, "return !(x ** y);"),
        ("let f = (x, y) => typeof(pow(x, y))", None, "return typeof (x ** y);"),
        // "Accepted departures where OCaml's program runs".
        (
            "@val external sql: taggedTemplate<int, int> = \"sql\"\nlet f = n => for i in sql`p${{use(1); num()}}q` to n { use(i) }",
            None,
            "for (let i = sql`p${use(1), num()}q`; i <= n; ++i) {",
        ),
        ("let f = () => { ignore(Some({\"a\": num()})); num() }", Some(" { a: num() };"), "({ a: num() });"),
        ("let f = () => { ignore((Some(\"use strict\"), num())); num() }", Some(" \"use strict\";"), "(\"use strict\");"),
    ];
    for (source, ocaml, expected) in forms {
        let [legacy, text] = compiled(&format!("{EXTERNALS}{source}"), "Form.res", &CompilerOptions::default());
        let line = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
        assert!(line(&text).contains(expected), "{text}");
        match ocaml {
            Some(ocaml) => assert!(line(&legacy).contains(ocaml), "{legacy}"),
            None => assert_eq!(reformatted(&text), reformatted(&legacy)),
        }
        assert!(reformatted(&text).is_ok(), "{text}");
    }
}

/// A point or an exponent behind the prefix `0b` or `0o` passes the parser and
/// is no number. Both printers and both lowerings (check mode) write OCaml's
/// text ("Forms where OCaml's program does not run").
#[test]
fn a_float_behind_a_radix_prefix_is_ocaml_s_text() {
    const SOURCE: &str = "let a = 0b1.5\nlet b = 0o1.5\nlet c = 0b1e3\nlet d = -0b1.5\n\
        type t = | @as(0b1.5) A(int) | @as(2.5) B(int)\nlet e = A(1)\n\
        let g = x => switch x { | A(_) => 1 | B(_) => 2 }\n\
        type u = | @as(0o1.5) C | @as(3.5) D\nlet i = x => switch x { | C => 1 | D => 2 }\n\
        @unboxed type v = | @as(0b1.5) E | S(string)\nlet j = x => switch x { | E => 1 | S(_) => 2 }\n\
        let k = (0b1.5, 0b0.5)\n";
    for backend in [crate::bir::shadow::BackendMode::Legacy, crate::bir::shadow::BackendMode::Check] {
        let options = CompilerOptions { backend, ..CompilerOptions::default() };
        for text in compiled(SOURCE, "Radix.res", &options) {
            let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
            for expected in [
                "let a = b1.5;",
                "let b = o1.5;",
                "let c = b1e3;",
                "let d = -0b1.5;",
                "let e = { TAG: b1.5, _0: 1 };",
                "x.TAG === b1.5",
                "x === o1.5",
                "x === b1.5",
            ] {
                assert!(text.contains(expected), "{expected}\n{text}");
            }
            assert!(text.contains("[b1.5, b0.5]") || text.contains("[ b1.5, b0.5 ]"), "{text}");
        }
    }
}

/// A call of an external named as a prefix operator is that operator: it has
/// parentheses where a member is read of it, where it is called, and on the
/// left of a power. All printers write the same program.
#[test]
fn a_call_of_an_operator_is_the_operator_everywhere() {
    const EXTERNALS: &str = "external pow: (float, float) => float = \"%pow\"\nexternal any: 'a => 'b = \"%identity\"\n\
        @get external length: 'a => int = \"length\"\n";
    for name in ["delete", "void", "typeof", "await"] {
        let externals = format!("{EXTERNALS}external op: 'a => 'b = \"{name}\"\nexternal two: ('a, 'b) => 'c = \"{name}\"\n");
        for (body, expected) in [
            ("op(V)", "return OP x.y;"),
            ("op(any(op(V)))", "return OP OP x.y;"),
            ("two(V, 1)", "return OP (x.y, 1);"),
            ("length(op(V))", "return (OP x.y).length;"),
            ("any(op(V))(1)", "return (OP x.y)(1);"),
            ("pow(op(V), 2.)", "return (OP x.y) ** 2;"),
            ("pow(2., op(V))", "return 2 ** OP x.y;"),
        ] {
            // JavaScript deletes no variable, but a member.
            let source = format!("{externals}let f = x => {}", body.replace('V', "x[\"y\"]"));
            // The function to wait in, without the promises of the runtime.
            let texts = compiled(&source, "Form.res", &CompilerOptions::default());
            let [legacy, text] = texts.map(|text| reformatted(&text.replace("function f(x)", "async function f(x)")).unwrap());
            let expected = expected.replace("OP", name);
            assert!(text.contains(&expected), "{expected}\n{text}");
            assert_eq!(text, legacy, "{name}: {body}");
        }
    }
}

/// Two sources that reach the decisions of the seal, against what the OCaml
/// compiler itself writes of them (`tests/fixtures/seal`).
#[test]
fn the_seal_decides_as_the_ocaml_compiler_does() {
    let sources = [
        ("Seal", include_str!("../../tests/fixtures/seal/Seal.res"), include_str!("../../tests/fixtures/seal/Seal.ocaml.js")),
        ("SealJsx", include_str!("../../tests/fixtures/seal/SealJsx.res"), include_str!("../../tests/fixtures/seal/SealJsx.ocaml.js")),
    ];
    for (name, source, ocaml) in sources {
        let jsx = name == "SealJsx";
        let options = CompilerOptions {
            output_module_format: Some(ModuleFormat::CommonJs),
            jsx_version: jsx.then_some(4),
            jsx_module: jsx.then(|| "Gen".into()),
            jsx_preserve: jsx,
            ..CompilerOptions::default()
        };
        let [legacy, written] = compiled(source, &format!("{name}.res"), &options);
        assert_eq!(reformatted(&written), reformatted(&legacy), "{name}");
        assert_eq!(reformatted(&written).unwrap(), reformatted(ocaml).unwrap(), "{name}");
    }
}

/// An imported component below a `@scope` that is no name cannot be a tag. OCaml
/// takes a component directly below it for one and writes `<X["a-b"].c />`, which
/// is no JavaScript; one name further down it writes the call, as every printer
/// here does for both ("Forms where OCaml's program does not run", 7).
#[test]
fn a_component_below_a_scope_that_is_no_name_is_a_call() {
    const REACT: &str = "module React = { type element\ntype component<'p>\ntype componentLike<'p, 'r> = 'p => 'r\n\
        external component: componentLike<'p, element> => component<'p> = \"%identity\"\n\
        @module(\"react/jsx-runtime\") external jsx: (component<'p>, 'p) => element = \"jsx\" }\n\
        module JsxC = { type props = {} }\n";
    for (scope, call) in [
        ("\"a-b\"", "JsxRuntime.jsx(X[\"a-b\"].c, {})"),
        ("(\"a-b\", \"d\")", "JsxRuntime.jsx(X[\"a-b\"].d.c, {})"),
        ("(\"d\", \"a-b\")", "JsxRuntime.jsx(X.d[\"a-b\"].c, {})"),
    ] {
        let source = format!(
            "{REACT}module C = {{ type props = {{}}\n\
             @module(\"x\") @scope({scope}) external make: React.component<props> = \"c\" }}\nlet e = <C />"
        );
        let options = CompilerOptions {
            jsx_version: Some(4),
            jsx_module: Some("React".into()),
            jsx_preserve: true,
            ..CompilerOptions::default()
        };
        let [legacy, written] = compiled(&source, "Form.res", &options);
        assert_eq!(reformatted(&written), reformatted(&legacy));
        assert!(written.contains(call), "{written}");
    }
}

/// The tag of an element decides between JSX and a call by how its name is
/// spelled, and by whether it is read as a member or as the tag of a variant.
#[test]
fn the_tag_of_an_element_is_that_of_the_legacy_printer() {
    use crate::ident::IdentFlags;
    use crate::js_ir::arena::{FieldPos, JsxInfo};
    use crate::js_ir::ModuleId;
    for (name, component) in [("component", false), ("Component", true), ("$component", true)] {
        for (module, read) in [(false, None), (false, Some(false)), (false, Some(true)), (true, None), (true, Some(false))] {
            let mut a = JsArena::default();
            let id = Ident::new(name, 0, IdentFlags::JS);
            let mut tag = if module {
                let external = Module::External { name: "m".into(), default: false, import_attributes: None };
                let module = a.qual_id(ModuleId { id, kind: external, dynamic_import: false }, None);
                a.expr(ExprKind::Qualified(module))
            } else {
                let id = a.ident_id(id);
                a.expr(ExprKind::Var(id))
            };
            if let Some(of_variant) = read {
                let field = a.str("field");
                tag = a.expr(match of_variant {
                    true => ExprKind::CamlBlockTag(tag, field),
                    false => ExprKind::StaticIndex(tag, field, FieldPos::new(None)),
                });
            }
            let (callee, child) = (a.expr(ExprKind::Null), a.expr(ExprKind::Bool(true)));
            let (props, children) = (a.prop_list(&[]), Some(a.expr_list(&[child])));
            let element = JsxInfo { callee, tag, spread: None, props, children, key: None, multi: false, fragment: false };
            let element = a.jsx_id(element);
            let element = a.expr(ExprKind::Jsx(element));
            let statements = vec![a.stmt(StmtKind::Exp(element))];
            for text in statements_agreed(statements, a, true) {
                // A member is a component whatever its object is called.
                let jsx = match read {
                    None => component,
                    Some(of_variant) => !of_variant,
                };
                assert_eq!(text.contains("</"), jsx, "{name} {module} {read:?}: {text}");
            }
        }
    }
}

/// The fields of a list cell are not indented and those of another block are
/// (`js_dump.ml`, `print_caml_block`), which the lines of a kept element show:
/// of two blocks in a unit, each has its own answer.
#[test]
fn a_list_cell_beside_another_block_has_its_own_indentation() {
    use crate::js_ir::arena::JsxInfo;
    use crate::js_ir::op::MutableFlag;
    use crate::lambda::TagInfo;
    for tags in [["::", "A"], ["A", "::"]] {
        let mut a = JsArena::default();
        let statements = tags.map(|tag| {
            let (callee, child, name) = (a.expr(ExprKind::Null), a.expr(ExprKind::Bool(true)), a.str("p"));
            let tag_name = a.expr(ExprKind::Str(name));
            let (props, children) = (a.prop_list(&[]), Some(a.expr_list(&[child])));
            let element = JsxInfo { callee, tag: tag_name, spread: None, props, children, key: None, multi: false, fragment: false };
            let element = a.jsx_id(element);
            let element = a.expr(ExprKind::Jsx(element));
            let (items, tag) = (a.expr_list(&[element, child]), a.tag_id(TagInfo::constructor(tag, 1)));
            let block = a.expr(ExprKind::CamlBlock(items, MutableFlag::Immutable, tag));
            let new = a.expr_list(&[block]);
            let new = a.expr(ExprKind::New(callee, Some(new)));
            a.stmt(StmtKind::Exp(new))
        });
        statements_agreed(statements.to_vec(), a, true);
    }
}

/// `let self = this;` stands after the directive of a method and the empty
/// statement of a `;` that is written in it.
#[test]
fn this_stands_after_the_directive_of_a_method() {
    use crate::ident::IdentFlags;
    use crate::js_ir::arena::FunInfo;
    for directive in [None, Some("'use x'"), Some("'use x';"), Some("'use x';;")] {
        let mut a = JsArena::default();
        let this = Ident::new("self", 7, IdentFlags::NONE);
        let (params, text, read) = (a.ident_list(&[this]), directive.map(|text| a.str(text)), a.ident_id(this));
        let read = a.expr(ExprKind::Var(read));
        let new = a.expr(ExprKind::New(read, None));
        let body = [a.stmt(StmtKind::Exp(new)), a.stmt(StmtKind::Return(read))];
        let body = a.stmt_list(&body);
        let method =
            FunInfo { is_method: true, params, loop_params: None, body, return_unit: false, async_: false, directive: text };
        let method = a.fun_id(method);
        let method = a.expr(ExprKind::Fun(method));
        let new = a.expr(ExprKind::New(method, None));
        let statements = vec![a.stmt(StmtKind::Exp(new))];
        for text in statements_agreed(statements, a, false) {
            assert!(text.contains("let self = this;\n"), "{directive:?}: {text}");
        }
    }
}

/// An element of every header: with and without a spread, a key and named
/// props, of every kind of name JSX can and cannot write, with no children and
/// with up to two, one of them alone or in an array, and as a fragment. JSX
/// where the legacy printer writes JSX, and its text.
#[test]
fn an_element_of_every_header_is_that_of_the_legacy_printer() {
    use crate::js_ir::arena::JsxInfo;
    let (mut kept, mut called) = (0, 0);
    let names = [None, Some("a"), Some("\\\"Data-x\""), Some("data-x"), Some("\\\"aria-label\""), Some("a b"), Some("Symbol")];
    let children = [(None, false), (Some(0), true), (Some(0), false), (Some(1), false), (Some(1), true), (Some(2), true), (Some(2), false)];
    for header in 0..names.len() * children.len() * 16 {
        let (bits, rest) = (header % 16, header / 16);
        let (name, (count, multi)) = (names[rest % names.len()], children[rest / names.len()]);
        let mut a = JsArena::default();
        let (callee, value) = (a.expr(ExprKind::Null), a.expr(ExprKind::Bool(true)));
        let text = a.str("p");
        let tag = a.expr(ExprKind::Str(text));
        let props = match name {
            None => vec![],
            Some("Symbol") => vec![(PropName::Symbol, value)],
            Some(name) => vec![(PropName::Lit(a.str(name)), value)],
        };
        let props = a.prop_list(&props);
        let children = count.map(|count| a.expr_list(&vec![value; count]));
        let [spread, key, fragment, preserve] = [0, 1, 2, 3].map(|bit| bits & 1 << bit != 0);
        let element =
            JsxInfo { callee, tag, spread: spread.then_some(value), props, children, key: key.then_some(value), multi, fragment };
        let element = a.jsx_id(element);
        let element = a.expr(ExprKind::Jsx(element));
        let statement = a.stmt(StmtKind::Exp(element));
        for text in statements_agreed(vec![statement], a, preserve) {
            *if text.contains("null(") { &mut called } else { &mut kept } += 1;
        }
    }
    // JSX: preserved, one of the names it can write (or none), and one of the
    // four lists of children it can hold. In two module formats.
    assert_eq!((kept, called), (2 * 5 * 4 * 8, 2 * (7 * 7 * 16 - 5 * 4 * 8)));
}

/// Every source of `tests/tests` and of the runtime in three outputs: an ES
/// module with JSX kept, CommonJS (of the runtime), and an ES module with a
/// source map and JSX called. The text of each is the legacy printer's after
/// `reformat`, and the mappings are its own. Needs the reference build of both.
/// `RESCRIPT_MAP_CORPUS` names a directory of sources to compile instead, each
/// alone, with a source map; `RESCRIPT_MAP_ORACLE` names the directory of the
/// OCaml compiler's outputs of them, to compare with instead.
#[test]
fn the_outputs_of_the_corpora_are_those_of_the_legacy_printer() {
    use crate::driver::compile_file_to_js_with_options;
    use crate::js_ir::source_map::SourceMapMode;
    use std::path::{Path, PathBuf};
    fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                sources(&path, out);
            } else if path.extension().is_some_and(|extension| extension == "res") {
                out.push(path);
            }
        }
    }
    let run = || {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let runtime = root.join("packages/@rescript/runtime");
        let mut files = Vec::new();
        sources(&root.join("tests/tests/src"), &mut files);
        let library = std::fs::read_dir(&runtime).unwrap().map(|entry| entry.unwrap().path());
        files.extend(library.filter(|path| path.extension().is_some_and(|extension| extension == "res")));
        let corpus = std::env::var_os("RESCRIPT_MAP_CORPUS");
        let oracle = std::env::var_os("RESCRIPT_MAP_ORACLE");
        if let Some(corpus) = &corpus {
            files.clear();
            sources(Path::new(corpus), &mut files);
        }
        files.sort();
        let directories: std::collections::BTreeSet<_> = files.iter().map(|path| path.parent().unwrap().to_path_buf()).collect();
        let output = tempfile::tempdir().unwrap();
        let stats = Arc::new(PrinterStats::default());
        let (mut outputs, mut mappings, mut skipped, mut wrong, mut joined) =
            (0, 0, 0, Vec::new(), Vec::new());
        for path in &files {
            let library = path.parent() == Some(runtime.as_path());
            let module = path.file_stem().unwrap().to_str().unwrap();
            // CommonJS for the runtime only: the reference build of
            // `tests/tests` has no CommonJS output its modules could require.
            for (format, preserve, map) in [
                (ModuleFormat::EsModule, true, SourceMapMode::None),
                (ModuleFormat::CommonJs, false, SourceMapMode::None),
                (ModuleFormat::EsModule, false, SourceMapMode::Hidden),
            ] {
                if format == ModuleFormat::CommonJs && !library || corpus.is_some() && map == SourceMapMode::None {
                    continue;
                }
                outputs += 1;
                let options = CompilerOptions {
                    runtime_path: Some(runtime.clone()),
                    include_paths: [
                        root.join("tests/tests/lib/rescript"),
                        root.join("tests/dependencies/rescript-react/lib/rescript"),
                        runtime.join("lib/rescript"),
                    ]
                    .into_iter()
                    .chain(directories.iter().cloned())
                    .collect(),
                    source_filename: Some(path.to_string_lossy().into_owned()),
                    source_map: map,
                    output_path: Some(output.path().join(module).with_extension("mjs")),
                    output_module_format: Some(format),
                    module_name: Some(format!("{}{}", module[..1].to_ascii_uppercase(), &module[1..])),
                    warning_specs: vec!["-a".into()],
                    jsx_preserve: preserve,
                    make_runtime: library,
                    nopervasives: library,
                    open_modules: if library { vec!["Pervasives".into()] } else { vec![] },
                    no_version_header: library,
                    experimental_let_unwrap: true,
                    check_div_by_zero: !library,
                    ..CompilerOptions::default()
                };
                // A program for another check may need a file that is not built.
                if corpus.is_some()
                    && let Err(error) = compile_file_to_js_with_options(path, &options)
                {
                    println!(
                        "skipped {}: {}",
                        path.display(),
                        error.to_string().lines().next().unwrap_or_default()
                    );
                    outputs -= 1;
                    skipped += 1;
                    continue;
                }
                let map_path = output.path().join(module).with_extension("mjs.map");
                let [(legacy, legacy_map), (text, text_map)] = [PrinterMode::Legacy, PrinterMode::Oxc(stats.clone())].map(|js_printer| {
                    let options = CompilerOptions { js_printer, ..options.clone() };
                    let code = compile_file_to_js_with_options(path, &options).unwrap_or_else(|error| panic!("{}: {error:#}", path.display()));
                    let map = (options.source_map != SourceMapMode::None).then(|| std::fs::read_to_string(&map_path).unwrap());
                    (code, map)
                });
                if let (Some(mut legacy_map), Some(mut text_map)) = (legacy_map, text_map) {
                    let mut expected = std::borrow::Cow::Borrowed(&legacy);
                    if let Some(oracle) = &oracle {
                        let file = Path::new(oracle).join(module).with_extension("mjs");
                        let Ok(code) = std::fs::read_to_string(&file) else {
                            skipped += 1;
                            continue;
                        };
                        *expected.to_mut() = code;
                        legacy_map =
                            std::fs::read_to_string(file.with_extension("mjs.map")).unwrap();
                        // The two were compiled in directories of their own.
                        for map in [&mut legacy_map, &mut text_map] {
                            let mut json: serde_json::Value = serde_json::from_str(map).unwrap();
                            for source in json["sources"].as_array_mut().unwrap() {
                                *source =
                                    source.as_str().unwrap().rsplit('/').next().unwrap().into();
                            }
                            *map = json.to_string();
                        }
                    }
                    match sourcemap_compare::compare([&expected, &legacy_map], [&text, &text_map]) {
                        Ok(found) => {
                            mappings += found.mappings;
                            wrong.extend(
                                found
                                    .wrong
                                    .into_iter()
                                    .map(|line| format!("{}: {line}", path.display())),
                            );
                            joined.extend(found.joined);
                        }
                        // `directives.res`: neither is JavaScript.
                        Err(_) if module == "directives" => {}
                        Err(error) => {
                            wrong.push(format!("{}: no JavaScript: {error}", path.display()))
                        }
                    }
                }
                if text != legacy {
                    let [text, legacy] = [text, legacy].map(|text| {
                        // The parser of `reformat` reads no member of an element,
                        // which OCaml writes too.
                        reformatted(&text.replace("let key = <li", "let key = (<li").replace("</li>.key", "</li>).key"))
                            .unwrap_or_else(|error| panic!("{}: {error}", path.display()))
                    });
                    assert!(text == legacy, "{}\n{text}\n--- legacy\n{legacy}", path.display());
                }
            }
        }
        let coverage = stats.snapshot();
        println!("{} written, {:?} refused", coverage.supported, coverage.unsupported);
        assert_eq!(coverage.unsupported.len(), 0);
        assert_eq!(coverage.supported, outputs);
        println!(
            "{mappings} mappings, {} joined, {} of them on two lines, {skipped} skipped, {} differences\n{}",
            joined.len(),
            joined
                .iter()
                .filter(|joined| joined.is_on_two_lines())
                .count(),
            wrong.len(),
            wrong.join("\n")
        );
        assert!(wrong.is_empty(), "the mappings of the printer in use");
    };
    std::thread::Builder::new().stack_size(64 << 20).spawn(run).unwrap().join().unwrap();
}

/// The outputs with a source map in the directory `RESCRIPT_MAP_ORACLE`, of the
/// OCaml compiler or of the printer in use, against those of the same names in
/// `RESCRIPT_MAP_OURS`: for whole projects.
#[test]
#[ignore = "reads two directories of outputs"]
fn the_outputs_of_two_directories_have_one_map() {
    let directory = |name| std::path::PathBuf::from(std::env::var_os(name).expect(name));
    let (oracle, ours) = (
        directory("RESCRIPT_MAP_ORACLE"),
        directory("RESCRIPT_MAP_OURS"),
    );
    let (mut work, mut maps) = (vec![oracle.clone()], Vec::new());
    while let Some(at) = work.pop() {
        for entry in std::fs::read_dir(at).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                work.push(path);
            } else if path.extension().is_some_and(|extension| extension == "map") {
                maps.push(path.strip_prefix(&oracle).unwrap().to_path_buf());
            }
        }
    }
    maps.sort();
    let (mut mappings, mut wrong, mut joined) = (0, 0, Vec::new());
    for name in &maps {
        let read = |directory: &std::path::Path| {
            let map = directory.join(name);
            let text = std::fs::read_to_string(map.with_extension("")).ok()?;
            let mut json: serde_json::Value =
                serde_json::from_str(&std::fs::read_to_string(map).ok()?).unwrap();
            for source in json["sources"].as_array_mut().unwrap() {
                *source = source.as_str().unwrap().rsplit('/').next().unwrap().into();
            }
            Some((text, json.to_string()))
        };
        let (text, map) = read(&oracle).unwrap();
        let Some((our_text, our_map)) = read(&ours) else {
            println!("{}: lost: no map", name.display());
            wrong += 1;
            continue;
        };
        match sourcemap_compare::compare([&text, &map], [&our_text, &our_map]) {
            Ok(found) => {
                mappings += found.mappings;
                wrong += found.wrong.len();
                found
                    .wrong
                    .iter()
                    .for_each(|line| println!("{}: {line}", name.display()));
                let two = found
                    .joined
                    .iter()
                    .filter(|joined| joined.is_on_two_lines());
                two.for_each(|joined| println!("{}: two lines: {joined:?}", name.display()));
                joined.extend(found.joined);
            }
            Err(error) => println!("{}: no JavaScript: {error}", name.display()),
        }
    }
    println!(
        "{} files, {mappings} mappings, {} joined, {} of them on two lines, {wrong} differences",
        maps.len(),
        joined.len(),
        joined
            .iter()
            .filter(|joined| joined.is_on_two_lines())
            .count()
    );
    assert!(!maps.is_empty() && wrong == 0);
}
