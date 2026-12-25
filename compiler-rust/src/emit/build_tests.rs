//! The walk of the JS IR into the builder (THREE_TREES 11.4, "The opt-in
//! printer on the builder"), against the legacy printer; and the copy of a unit
//! that every file of a test is printed from too.
use super::super::builder::Kind;
use super::super::builder_copy::{Fresh, Named, Released};
use super::*;
use crate::js_ir::Number;
use crate::name::Name;

/// What the copy of a unit asks for, from the tables of the unit: a name, a
/// label and a header like those of its original.
struct Copies<'t, 'r> {
    facts: &'t mut Facts<'r>,
    names: &'t mut Names,
    /// The variables the copy made its own of.
    asked: Vec<u32>,
}

impl Fresh for Copies<'_, '_> {
    fn enter(&mut self, _: u32) {}
    fn leave(&mut self) {}
    fn site(&mut self, _: Named, _: u32) -> u32 {
        0
    }
    fn wrapped(&mut self) {}
    fn counter(&mut self, _: u32) {}
    fn variable(&mut self, source: u32) -> u32 {
        self.asked.push(source);
        let name = Some(self.names.name(source)).filter(|name| !name.is_empty()).map(Name::new);
        self.names.unbound(name)
    }
    fn label(&mut self, source: u32) -> u32 {
        self.facts.label(self.facts.labels[source as usize])
    }
    fn this(&self, source: u32) -> Option<u32> {
        self.facts.functions[source as usize].this
    }
    fn function(&mut self, source: u32, this: Option<u32>) -> u32 {
        assert_eq!(this.is_some(), self.this(source).is_some());
        let source = self.facts.functions[source as usize].source;
        self.facts.function(Header { source, this })
    }
}

/// What a release says of `list`, sorted.
fn released(b: &mut Builder<'_>, list: List) -> (u32, Vec<Released>) {
    let mut given = Vec::new();
    let count = b.release_list(list, |released| given.push(released));
    given.sort_unstable();
    (count, given)
}

/// A copy of the statements of a unit, after two checks of
/// [`Builder::release`]: it gives back every reference, binder and header the
/// walk made, and of a copy as much as of its original.
pub(in crate::emit) fn copied(b: &mut Builder<'_>, facts: &mut Facts<'_>, names: &mut Names, list: List) -> List {
    let bound = names.all().len();
    let mut copies = Copies { facts, names, asked: Vec::new() };
    let (nodes, rows) = (b.nodes(), |b: &Builder<'_>, from: usize| {
        let mut kinds = b.rows.iter().skip(from + 1).map(|row| row.kind as u8).collect::<Vec<_>>();
        kinds.sort_unstable();
        kinds
    });
    let made = rows(b, 0);
    let copy = b.copy_list(list, &mut copies);
    let copy_rows = rows(b, nodes);
    let (count, given) = released(b, list);
    let vars = given.iter().filter(|given| matches!(given, Released::Var { .. })).count();
    let of = |kinds: &[u8], kind: Kind| kinds.iter().filter(|k| **k == kind as u8).count();
    assert_eq!(vars, of(&copy_rows, Kind::Var), "the references of a copy are those released");
    assert!(of(&made, Kind::Var) >= vars);
    // The names of a copy are its original's, so the text does not tell.
    let mut own = vec![true; bound];
    copies.asked.drain(..).for_each(|source| own[source as usize] = false);
    for row in b.rows.iter().skip(nodes + 1).filter(|row| row.kind == Kind::Var) {
        assert!(own.get(row.payload as usize) != Some(&false), "a reference of the copy to a variable its original binds");
    }
    assert_eq!(given.iter().filter(|given| matches!(given, Released::Function(_))).count(), of(&copy_rows, Kind::Fun));
    assert!(b.literals[..].iter().filter(|body| **body == List::TAKEN).count() >= of(&copy_rows, Kind::Fun));
    assert!(count as usize <= copy_rows.len());
    copy
}

/// The walk of `block` alone, and the steps the builder counted for it.
fn walked(a: &JsArena, block: &[Stmt]) -> Result<u64> {
    let allocator = oxc_allocator::Allocator::default();
    let (mut b, mut names, mut facts) = (Builder::new(&allocator), Names::default(), Facts::default());
    let mut build =
        Build { b: &mut b, a, names: &mut names, facts: &mut facts, spans: None, chain: Vec::new(), values: Vec::new() };
    build.block(block)?;
    assert!(build.chain.is_empty() && build.values.is_empty());
    Ok(b.steps)
}

/// The file of `block`, which is that of the legacy printer after `reformat`,
/// whose layout is a fixed point of it.
fn oracle(a: JsArena, block: Vec<Stmt>, debug: bool) -> String {
    use super::super::builder_file::tests::reformatted;
    let (legacy, actual) = written(a, block, debug).unwrap();
    assert_eq!(reformatted(&legacy).unwrap(), actual, "{legacy}");
    assert_eq!(reformatted(&actual).unwrap(), actual);
    actual
}

/// The file of `block` as the legacy printer and as this one write it.
fn written(a: JsArena, block: Vec<Stmt>, debug: bool) -> Result<(String, String)> {
    use crate::js_ir::arena::{JsDepsProgram, JsProgram};
    let p = JsDepsProgram { program: JsProgram::new_in(block, vec![], a), modules: vec![], side_effect: None };
    let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    let legacy =
        crate::js_ir::program_printer::print_deps_program_with_directives_and_options(&p, Some(&resolver), &[], debug, false, true);
    let (actual, _) = crate::emit::emit(&p, &resolver, &[], debug, false, true)?;
    Ok((legacy, actual))
}

/// [`oracle`] of `values`, each in a declaration.
fn values_oracle(mut a: JsArena, values: &[Expr], debug: bool) -> String {
    let block = values.iter().enumerate().map(|(at, value)| {
        let decl = crate::js_ir::arena::VarDecl {
            ident: crate::ident::Ident::new("value", at as i32 + 1, crate::ident::IdentFlags::NONE),
            value: Some(*value),
            property: crate::js_ir::op::Property::Strict,
            ident_info: Default::default(),
        };
        let decl = a.var_id(decl);
        a.stmt(StmtKind::Variable(decl))
    });
    let block = block.collect();
    oracle(a, block, debug)
}

mod block_tests {
    use super::*;
    use crate::js_ir::build::exp as E;
    use crate::js_ir::op::MutableFlag;
    use crate::lambda::{TagInfo, lam_tag_info::RecordInlinedTag};
    use crate::types::{VariantBlock, VariantLiteralTag as T};

    fn oracle(tag: TagInfo, undefined: &[bool]) {
        for mutable in [MutableFlag::Immutable, MutableFlag::Mutable] {
            for debug in [false, true] {
                let mut arena = JsArena::new();
                let values: Vec<_> = undefined
                    .iter()
                    .enumerate()
                    .map(|(i, &u)| {
                        if u {
                            E::new(ExprKind::Undefined { is_unit: false }, &mut arena)
                        } else {
                            E::number(Number::int(i as i32), &mut arena)
                        }
                    })
                    .collect();
                let items = E::list(&values, &mut arena);
                let info = arena.tag_id(tag.clone());
                let expr = E::new(ExprKind::CamlBlock(items, mutable, info), &mut arena);
                super::values_oracle(arena, &[expr], debug);
            }
        }
    }

    #[test]
    fn tuple_and_lowered_option_arrays() {
        for tag in [
            TagInfo::Tuple,
            TagInfo::Some,
            TagInfo::SomeNotNested,
            TagInfo::ModuleExport(vec![]),
        ] {
            oracle(tag, &[false, true]);
        }
    }
    #[test]
    fn record_array() {
        let TagInfo::Record(mut r) = TagInfo::ref_tag() else {
            unreachable!()
        };
        r.array = true;
        oracle(TagInfo::Record(r), &[false, true]);
    }
    #[test]
    fn record_keys_and_optional_fields() {
        oracle(
            TagInfo::record(
                vec![
                    ("optional".into(), true),
                    ("required".into(), false),
                    ("__proto__".into(), false),
                    ("123".into(), false),
                    ("a-b".into(), false),
                    ("default".into(), false),
                    ("present".into(), true),
                ],
                crate::parser::ast::MutableFlag::Immutable,
            ),
            &[true, true, false, false, false, false, false],
        );
        oracle(
            TagInfo::record(vec![], crate::parser::ast::MutableFlag::Immutable),
            &[],
        );
    }
    fn inline(tagged: bool) -> TagInfo {
        let TagInfo::Constructor(c) = TagInfo::constructor("Inline", 1) else {
            unreachable!()
        };
        let runtime = if tagged {
            VariantBlock::Tagged(*c.runtime)
        } else {
            VariantBlock::Untagged {
                tag: c.runtime.tag,
                block_type: crate::types::VariantBlockType::Object,
            }
        };
        TagInfo::RecordInlined(Box::new(RecordInlinedTag {
            name: "Inline".into(),
            num_nonconst: 1,
            fields: vec![("gone".into(), true), ("kept".into(), false)],
            mutable_flag: crate::parser::ast::MutableFlag::Immutable,
            runtime: Box::new(runtime),
        }))
    }
    #[test]
    fn tagged_inline_record() {
        oracle(inline(true), &[true, true]);
    }
    #[test]
    fn untagged_inline_record() {
        oracle(inline(false), &[true, true]);
    }
    #[test]
    fn module_fields() {
        oracle(
            TagInfo::Module(vec!["default".into(), "a-b".into(), "value".into()]),
            &[false, false, true],
        );
    }
    #[test]
    fn constructor_and_tag_literals() {
        for literal in [
            T::String("A".into()),
            T::Int(-42),
            T::Float("-1.5".into()),
            T::Float("0x1.8".into()),
            T::Float("-0x1p-1".into()),
            T::Float("1_000.5".into()),
            T::Float("007.5".into()),
            T::Float("0e1".into()),
            T::Float("-007.5".into()),
            T::Float("0_00.5".into()),
            T::BigInt("-12345678901234567890".into()),
            T::Bool(true),
            T::Null,
            T::Undefined,
        ] {
            let TagInfo::Constructor(mut c) = TagInfo::constructor("A", 1) else {
                unreachable!()
            };
            c.runtime.tag.literal = literal;
            c.runtime.tag_name = Some("custom-tag".into());
            oracle(TagInfo::Constructor(c), &[false, true]);
        }
    }
    #[test]
    fn list_cells() {
        for values in [&[][..], &[false, false][..], &[false, true, false][..]] {
            oracle(TagInfo::constructor("::", 1), values);
        }
    }
    #[test]
    fn polymorphic_variant() {
        oracle(TagInfo::poly_var("ignored"), &[false, true]);
        oracle(TagInfo::poly_var("ignored"), &[false]);
    }
    #[test]
    fn extension() {
        oracle(TagInfo::Extension, &[false, true, false]);
    }
    #[test]
    fn record_extension() {
        oracle(
            TagInfo::RecordExt {
                fields: vec!["__proto__".into(), "123".into()],
                mutable_flag: crate::parser::ast::MutableFlag::Mutable,
            },
            &[false, true, false, true],
        );
    }
    #[test]
    fn mismatched_metadata_uses_array() {
        for tag in [TagInfo::ref_tag(), inline(true), TagInfo::Module(vec![])] {
            oracle(tag, &[false, true, false]);
        }
    }
}

mod statement_tests {
    use super::*;
    use crate::ident::{Ident, IdentFlags};
    use crate::js_ir::arena::*;
    use crate::js_ir::op::MutableFlag;
    use crate::js_ir::ForDirection;
    use crate::lambda::{SwitchCaseTag, TagInfo};

    fn id(a: &mut JsArena, name: &str, stamp: i32) -> IdentId {
        a.ident_id(Ident::new(name, stamp, IdentFlags::NONE))
    }
    fn number(a: &mut JsArena, n: i32) -> Expr {
        let n = a.number_id(Number::int(n));
        a.expr(ExprKind::Number(n))
    }
    fn oracle(a: JsArena, block: Vec<Stmt>) {
        super::oracle(a, block, false);
    }

    #[test]
    fn ranges_labels_and_finish_collisions() {
        for direction in [ForDirection::Upto, ForDirection::Downto, ForDirection::Up] {
            for cached in [false, true] {
                for initialized in [false, true] {
                    let mut a = JsArena::new();
                    let i = id(&mut a, "i", 1);
                    let reserved = id(&mut a, "i_finish", 2);
                    let reserved = a.expr(ExprKind::Var(reserved));
                    let start = number(&mut a, 0);
                    let one = number(&mut a, 1);
                    let end = if cached {
                        a.expr(ExprKind::Bin(BinOp::Plus, reserved, one))
                    } else {
                        one
                    };
                    let label = a.str("outer");
                    let cont = a.stmt(StmtKind::Continue(Some(label)));
                    let body = a.stmt_list(&[cont]);
                    let f = a.for_range_id(ForRangeInfo {
                        label: Some(label),
                        init: initialized.then_some(start),
                        end,
                        ident: i,
                        direction,
                        body,
                    });
                    let first = a.stmt(StmtKind::ForRange(f));
                    let second = a.stmt(StmtKind::ForRange(f));
                    oracle(a, vec![first, second]);
                }
            }
        }
    }
    #[test]
    fn while_and_iteration() {
        for await_ in [false, true] {
            let mut a = JsArena::new();
            let i = id(&mut a, "item", 1);
            let iterable = a.expr(ExprKind::Array(ExprList::EMPTY, MutableFlag::Immutable));
            let label = a.str("outer");
            let br = a.stmt(StmtKind::Break(Some(label)));
            let body = a.stmt_list(&[br]);
            let yes = a.expr(ExprKind::Bool(true));
            let w = a.stmt(StmtKind::While(None, yes, body));
            let body = a.stmt_list(&[w]);
            let f = a.for_of_id(ForOfInfo {
                label: Some(label),
                ident: i,
                iterable,
                body,
            });
            let s = a.stmt(if await_ {
                StmtKind::ForAwaitOf(f)
            } else {
                StmtKind::ForOf(f)
            });
            oracle(a, vec![s]);
        }
    }
    #[test]
    fn switch_fallthrough_and_breaks() {
        let mut a = JsArena::new();
        let value = number(&mut a, 3);
        let throw = a.stmt(StmtKind::Throw(value));
        let body = a.stmt_list(&[throw]);
        let empty = Clause {
            body: StmtList::EMPTY,
            should_break: false,
            comment: None,
            source_loc: None,
        };
        let break_ = Clause {
            should_break: true,
            ..empty
        };
        let full = Clause { body, ..break_ };
        let info = a.int_switch_id(IntSwitchInfo {
            clauses: vec![(-1, empty), (0, break_), (1, full)],
            default: Some(body),
        });
        let ints = a.stmt(StmtKind::IntSwitch(value, info));
        let clauses = [
            SwitchCaseTag::String("key".into()),
            SwitchCaseTag::Int(4_294_967_296),
            SwitchCaseTag::Float("-2.5".into()),
            SwitchCaseTag::Float("0x1.8".into()),
            SwitchCaseTag::Float("-0x1p-1".into()),
            SwitchCaseTag::Float("1_000.5".into()),
            SwitchCaseTag::Float("0e1".into()),
            SwitchCaseTag::Float("-007.5".into()),
            SwitchCaseTag::BigInt("123".into()),
            SwitchCaseTag::BigInt("-000123".into()),
            SwitchCaseTag::BigInt("1_000".into()),
            SwitchCaseTag::BigInt("+000".into()),
            SwitchCaseTag::Bool(false),
            SwitchCaseTag::Null,
            SwitchCaseTag::Undefined,
        ]
        .into_iter()
        .map(|tag_type| StringClauseInfo {
            tag_type,
            clause: full,
        })
        .collect();
        let info = a.string_switch_id(StringSwitchInfo {
            clauses,
            default: Some(StmtList::EMPTY),
        });
        let strings = a.stmt(StmtKind::StringSwitch(value, info));
        oracle(a, vec![ints, strings]);
    }
    #[test]
    fn throw_exception_fields_and_try() {
        for record in [false, true] {
            let mut a = JsArena::new();
            let exn = id(&mut a, "exn", 1);
            let payload = id(&mut a, "exn", 2);
            let value = a.expr(ExprKind::Var(payload));
            let items = a.expr_list(&[value, value]);
            let tag = a.tag_id(if record {
                TagInfo::RecordExt {
                    fields: vec!["message".into()],
                    mutable_flag: crate::parser::ast::MutableFlag::Immutable,
                }
            } else {
                TagInfo::Extension
            });
            let value = a.expr(ExprKind::CamlBlock(items, MutableFlag::Immutable, tag));
            let throw = a.stmt(StmtKind::Throw(value));
            let body = a.stmt_list(&[throw]);
            let value = a.expr(ExprKind::Var(exn));
            let throw = a.stmt(StmtKind::Throw(value));
            let catch = a.stmt_list(&[throw]);
            let info = a.try_id(TryInfo {
                body,
                catch: Some((exn, catch)),
                finally: Some(StmtList::EMPTY),
            });
            let s = a.stmt(StmtKind::Try(info));
            oracle(a, vec![s]);
        }
    }
    #[test]
    fn assignment_and_unit_tail() {
        for trivial in [false, true] {
            let mut a = JsArena::new();
            let x = id(&mut a, "x", 1);
            let x = a.expr(ExprKind::Var(x));
            let one = number(&mut a, 1);
            let assign = a.expr(ExprKind::Bin(BinOp::Eq, x, one));
            let seq = a.expr(ExprKind::Seq(one, assign));
            let ret = a.stmt(StmtKind::Return(if trivial { one } else { seq }));
            let debug = a.stmt(StmtKind::Debugger);
            let body = a.stmt_list(&[debug, ret]);
            let params = a.ident_list(&[]);
            let f = a.fun_id(FunInfo {
                is_method: false,
                params,
                loop_params: None,
                body,
                return_unit: true,
                async_: false,
                directive: None,
            });
            let f = a.expr(ExprKind::Fun(f));
            let v = a.var_id(VarDecl {
                ident: Ident::new("effect", 3, IdentFlags::NONE),
                value: Some(f),
                property: crate::js_ir::op::Property::Strict,
                ident_info: Default::default(),
            });
            let s = a.stmt(StmtKind::Variable(v));
            oracle(a, vec![s]);
        }
    }
}

mod remaining_expression_tests {
    use super::*;
    use crate::js_ir::build::exp as E;

    fn oracle(arena: JsArena, values: &[Expr]) {
        super::values_oracle(arena, values, false);
    }

    #[test]
    fn canonical_numeric_members_match_legacy() {
        use crate::js_ir::arena::FieldPos;
        for key in [
            "0",
            "1",
            "-1",
            "-0",
            "00",
            "01",
            "+1",
            "9007199254740993",
            "9223372036854775807",
            "-9223372036854775808",
            "9223372036854775808",
        ] {
            let mut a = JsArena::new();
            let value = E::new(ExprKind::Undefined { is_unit: false }, &mut a);
            let key = a.str(key);
            let expr = E::new(
                ExprKind::StaticIndex(value, key, FieldPos::new(None)),
                &mut a,
            );
            oracle(a, &[expr]);
        }
    }

    #[test]
    fn runtime_jsx_and_rest_expression_oracle() {
        let mut a = JsArena::new();
        let value = E::new(ExprKind::Undefined { is_unit: false }, &mut a);
        let mut values = Vec::new();
        for multi in [false, true] {
            for spread in [None, Some(value)] {
                for has_children in [false, true] {
                    let props = a.prop_list(&[]);
                    let children = has_children.then(|| a.expr_list(&[value]));
                    let jsx = a.jsx_id(crate::js_ir::arena::JsxInfo {
                        callee: value,
                        tag: value,
                        spread,
                        props,
                        children,
                        key: Some(value),
                        multi,
                        fragment: false,
                    });
                    let expr = a.expr(ExprKind::Jsx(jsx));
                    values.push(expr);
                }
            }
        }
        for labels in [vec![], vec!["a", "with-dash", "__proto__"]] {
            let fields = a.rest_id(
                labels
                    .into_iter()
                    .map(|label| crate::js_ir::RecordRestField {
                        label: label.into(),
                        ident: None,
                    })
                    .collect(),
            );
            let rest = a.expr(ExprKind::RecordRest(fields, value));
            let rest = a.expr_list(&[rest]);
            values.push(a.expr(ExprKind::Array(rest, MutableFlag::Immutable)));
        }
        oracle(a, &values);
    }

    #[test]
    fn string_spine_does_not_bypass_comment_rejection() {
        let mut a = JsArena::new();
        let value = a.expr(ExprKind::Null);
        let inner = a.expr_commented(ExprKind::StringAppend(value, value), "keep me");
        let root = a.expr(ExprKind::StringAppend(value, inner));
        let statement = a.stmt(StmtKind::Exp(root));
        let error = Unsupported("non-decoration expression comment");
        assert_eq!(walk::string_leaves(&a, root, &mut Vec::new(), |_| Ok(())), Err(error));
        // The naming pass refuses the unit, so the walk does not look.
        assert_eq!(super::written(a, vec![statement], false).unwrap_err(), error);
    }

    #[test]
    fn nullish_comparison_oracle() {
        let mut a = JsArena::new();
        // A node each, as every occurrence of a name has.
        let name = a.ident_id(crate::ident::Ident::create_js("name"));
        let (first, second) = (a.expr(ExprKind::Var(name)), a.expr(ExprKind::Var(name)));
        let null = a.expr(ExprKind::Null);
        let undefined = a.expr(ExprKind::Undefined { is_unit: false });
        let mut values = Vec::new();
        for (left, right) in [(null, undefined), (undefined, null), (null, null)] {
            let left = a.expr(ExprKind::Bin(BinOp::EqEqEq, first, left));
            let right = a.expr(ExprKind::Bin(BinOp::EqEqEq, second, right));
            values.push(a.expr(ExprKind::Bin(BinOp::Or, left, right)));
        }
        oracle(a, &values);
    }

    #[test]
    fn string_append_preserves_both_associations() {
        let mut a = JsArena::new();
        let one = E::number(Number::int(1), &mut a);
        let two = E::number(Number::int(2), &mut a);
        let three = E::number(Number::int(3), &mut a);
        let pair = E::new(ExprKind::StringAppend(one, two), &mut a);
        let left = E::new(ExprKind::StringAppend(pair, three), &mut a);
        let right = E::new(ExprKind::StringAppend(three, pair), &mut a);
        oracle(a, &[left, right]);
    }

    #[test]
    fn optional_helper_omits_only_synthetic_unit() {
        let mut a = JsArena::new();
        let mut values = Vec::new();
        for unit in [true, false] {
            let value = E::new(ExprKind::Undefined { is_unit: unit }, &mut a);
            values.push(E::new(ExprKind::OptionalBlock(value, false), &mut a));
        }
        let number = E::number(Number::int(1), &mut a);
        values.push(E::new(ExprKind::OptionalBlock(number, false), &mut a));
        oracle(a, &values);
    }

    #[test]
    fn flat_call_uses_apply_null_array() {
        let mut a = JsArena::new();
        let value = E::new(ExprKind::Undefined { is_unit: false }, &mut a);
        let expr = E::new(ExprKind::FlatCall(value, value), &mut a);
        oracle(a, &[expr]);
    }

    #[test]
    fn ten_thousand_term_string_chain_builds_and_names_iteratively() {
        let mut a = JsArena::new();
        let value = E::number(Number::int(1), &mut a);
        let mut expr = value;
        for _ in 1..10_000 {
            expr = E::new(ExprKind::StringAppend(value, expr), &mut a);
        }
        let mut count = 0;
        walk::string_leaves(&a, expr, &mut Vec::new(), |_| {
            count += 1;
            Ok(())
        })
        .unwrap();
        assert_eq!(count, 10_000);
        let stmt = a.stmt(StmtKind::Exp(expr));
        // The numbers, the concatenations and the statement with its list.
        assert_eq!(super::walked(&a, &[stmt]).unwrap(), 10_000 + 9_999 + 2);
        let program = crate::js_ir::arena::JsDepsProgram {
            program: crate::js_ir::arena::JsProgram::new_in(vec![stmt], vec![], a),
            modules: vec![],
            side_effect: None,
        };
        let resolver = crate::js_ir::ModulePathResolver::from_compile_options(
            None, None, None, None, None, None, false,
        );
        Names::collect(&program, &resolver, false).unwrap();
    }
}

/// Shapes of a unit that nest or repeat `n` times.
fn shape(name: &str, n: usize) -> (JsArena, Vec<Stmt>) {
    use crate::ident::{Ident, IdentFlags};
    use crate::js_ir::arena::{ExprList, FunInfo};
    let mut a = JsArena::new();
    let id = a.ident_id(Ident::new("f", 0, IdentFlags::JS));
    let callee = a.expr(ExprKind::Var(id));
    let mut value = a.expr(ExprKind::New(callee, None));
    match name {
        "statements" => {
            let block = (0..n)
                .map(|_| {
                    let value = a.expr(ExprKind::New(callee, None));
                    a.stmt(StmtKind::Exp(value))
                })
                .collect();
            return (a, block);
        }
        "elements" => {
            let items = a.expr_list(&vec![value; n]);
            value = a.expr(ExprKind::Array(items, MutableFlag::Immutable));
        }
        "expressions" => {
            for _ in 0..n {
                let argument = a.expr_list(&[value]);
                value = a.expr(ExprKind::New(callee, Some(argument)));
            }
        }
        "functions" => {
            for _ in 0..n {
                let body = [a.stmt(StmtKind::Debugger), a.stmt(StmtKind::Return(value))];
                let (params, body) = (a.ident_list(&[]), a.stmt_list(&body));
                let info =
                    FunInfo { is_method: false, params, loop_params: None, body, return_unit: false, async_: false, directive: None };
                let info = a.fun_id(info);
                value = a.expr(ExprKind::Fun(info));
            }
            // A function nobody calls is a statement in parentheses.
            value = a.expr(ExprKind::New(value, Some(ExprList::EMPTY)));
        }
        "concatenations" => {
            for _ in 0..n {
                value = a.expr(ExprKind::StringAppend(callee, value));
            }
        }
        _ => unreachable!("{name}"),
    }
    let statement = a.stmt(StmtKind::Exp(value));
    (a, vec![statement])
}

/// The walk counts one step per node, and per operand and statement put into a
/// list, however the unit nests.
#[test]
fn the_walk_costs_its_nodes_however_they_nest() {
    let run = || {
        for name in ["statements", "elements", "expressions", "functions", "concatenations"] {
            let [small, large] = [1_000, 10_000].map(|n| {
                let (a, block) = shape(name, n);
                walked(&a, &block).unwrap()
            });
            assert!(small >= 1_000, "{name}");
            // The part that does not repeat is counted once in each.
            let part = (large - small) / 9_000;
            assert_eq!((large - small) % 9_000, 0, "{name}: {small} {large}");
            assert!(part <= 8 && small - 1_000 * part <= 8, "{name}: {small} {large}");
        }
    };
    // The walk recurses on the nesting of the JS IR, as the naming pass does.
    std::thread::Builder::new().stack_size(512 << 20).spawn(run).unwrap().join().unwrap();
}

/// A worker keeps its storage: a unit costs the same after one a thousand
/// times as large as after itself, in steps and in allocations, and prints the
/// same text.
#[test]
fn a_unit_after_a_large_one_costs_what_it_costs() {
    use super::super::program::{FileOptions, Worker};
    use crate::js_ir::arena::{JsDepsProgram, JsProgram};
    let program = |n| {
        let (a, block) = shape("statements", n);
        JsDepsProgram { program: JsProgram::new_in(block, vec![], a), modules: vec![], side_effect: None }
    };
    let resolver = crate::js_ir::ModulePathResolver::from_compile_options(None, None, None, None, None, None, false);
    let options = FileOptions { debug: false, jsx_preserve: false, header: true };
    let (small, large) = (program(10), program(10_000));
    let mut worker = Worker::default();
    let mut emit = |program: &JsDepsProgram| {
        let (mut text, mut steps) = (None, 0);
        let counted = allocation_counter::measure(|| {
            text = Some(worker.emit(program, &resolver, &[], options, None, None, |b, _, _, list| {
                steps = b.steps;
                list
            }));
        });
        (text.unwrap().unwrap().0, steps, counted.count_total, counted.bytes_total)
    };
    emit(&small);
    let warm = emit(&small);
    let first = emit(&large);
    assert_eq!(emit(&small), warm);
    // The storage of the first large unit is there for the second.
    let second = emit(&large);
    assert!(second.2 < first.2 && second.3 < first.3, "{} {}", second.2, first.2);
    assert_eq!(second.0, first.0);
}

/// Nothing of a unit is in the facts of the next.
#[test]
fn emptied_facts_are_empty() {
    let mut a = JsArena::new();
    let (items, tag) = (a.empty_exprs(), a.tag_id(TagInfo::Tuple));
    let (info, keys, text) = (a.call_id(crate::js_ir::CallInfo::default()), a.prop_list(&[]), a.str("1"));
    let params = a.ident_list(&[]);
    let body = a.empty_block();
    let source = a.fun_id(crate::js_ir::arena::FunInfo {
        is_method: false,
        params,
        loop_params: None,
        body,
        return_unit: false,
        async_: false,
        directive: None,
    });
    let rest = a.rest_id(Vec::new());
    let mut facts = Facts::default();
    facts.label("outer");
    facts.call(info);
    facts.block(&a, items, MutableFlag::Immutable, tag);
    facts.function(Header { source, this: Some(1) });
    facts.keys(keys);
    facts.fields(rest);
    facts.json(text);
    let facts = facts.emptied();
    let lens = [facts.labels.len(), facts.calls.len(), facts.blocks.len(), facts.functions.len(), facts.keys.len(), facts.fields.len(), facts.json.len()];
    assert_eq!(lens, [0; 7]);
    assert!(facts.calls.capacity() > 0, "the storage stays");
}

/// What is handed down the walk or kept in its stacks for a node.
#[test]
fn sizes() {
    use std::mem::size_of;
    assert_eq!(size_of::<(Expr, bool)>(), 8);
    assert_eq!(size_of::<Option<u32>>(), 8);
    assert_eq!(size_of::<super::super::builder::J<'_>>(), 24);
}

/// `x === null || y === undefined` is one test when OCaml's `=` holds
/// (js_dump.ml:819). Both sides that decide it, `js_ir/equal.rs` for the naming
/// pass and `emit/builder_equal.rs` for the seal, are asked about each tree: it
/// is one with another of its make, and with none that differs in one thing.
mod one_tree {
    use super::*;
    use crate::ident::{Ident, IdentFlags};
    use crate::js_ir::arena::*;
    use crate::js_ir::op::{BigIntLit, FloatLit, MutableFlag, Property, UsedStats};
    use crate::js_ir::{CallInfo, CallKind, ForDirection, JsRawInfo, RecordRestField};
    use crate::lambda::{LamLoc, SwitchCaseTag, TagInfo};
    use oxc_span::{GetSpan, GetSpanMut};
    use std::sync::Arc;

    /// The tree without a difference for 0, else with the difference of that
    /// number.
    type Make = fn(&mut JsArena, u32) -> Expr;

    fn id(a: &mut JsArena, stamp: i32) -> IdentId {
        a.ident_id(Ident::new(format!("v{stamp}").as_str(), stamp, IdentFlags::NONE))
    }
    fn var(a: &mut JsArena, stamp: i32) -> Expr {
        let id = id(a, stamp);
        a.expr(ExprKind::Var(id))
    }
    fn number(a: &mut JsArena, n: Number) -> Expr {
        let n = a.number_id(n);
        a.expr(ExprKind::Number(n))
    }
    fn int(a: &mut JsArena, n: u32) -> Expr {
        number(a, Number::int(n as i32))
    }
    /// `v1(n)`.
    fn call(a: &mut JsArena, n: u32) -> Expr {
        let (callee, argument) = (var(a, 1), int(a, n));
        let (arguments, info) = (a.expr_list(&[argument]), a.call_id(CallInfo::default()));
        a.expr(ExprKind::Call(callee, arguments, info))
    }
    fn does(a: &mut JsArena, n: u32) -> StmtList {
        let call = call(a, n);
        let statement = a.stmt(StmtKind::Exp(call));
        a.stmt_list(&[statement])
    }
    fn header(a: &mut JsArena, params: &[i32], body: StmtList) -> FunInfo {
        let params: Vec<_> = params.iter().map(|stamp| Ident::new(format!("v{stamp}").as_str(), *stamp, IdentFlags::NONE)).collect();
        let params = a.ident_list(&params);
        FunInfo { is_method: false, params, loop_params: None, body, return_unit: false, async_: false, directive: None }
    }
    fn literal(a: &mut JsArena, info: FunInfo) -> Expr {
        let f = a.fun_id(info);
        a.expr(ExprKind::Fun(f))
    }
    /// `() => { kind }`.
    fn doing(a: &mut JsArena, kind: StmtKind) -> Expr {
        let statement = a.stmt(kind);
        let body = a.stmt_list(&[statement]);
        let info = header(a, &[], body);
        literal(a, info)
    }
    fn label(a: &mut JsArena, name: &str) -> Option<StrId> {
        Some(a.str(name))
    }
    fn case(body: StmtList, should_break: bool) -> Clause {
        Clause { body, should_break, comment: None, source_loc: None }
    }

    const TREES: &[(&str, u32, Make)] = &[
        ("a name", 1, |a, n| var(a, 2 + n as i32)),
        ("a float", 2, |a, n| number(a, Number::Float(FloatLit { f: ["1.5", "1.50", "0."][n as usize].into() }))),
        ("a zero", 1, |a, n| number(a, Number::Float(FloatLit { f: ["0.", "0.0"][n as usize].into() }))),
        ("an integer", 2, |a, n| number(a, Number::Int { i: if n == 1 { 98 } else { 97 }, c: (n == 2).then_some(97) })),
        ("a number with a comment", 2, |a, n| {
            let number = int(a, 0);
            a.with_expr_comment(number, [Some("A"), Some("B"), None][n as usize])
        }),
        ("a pure call", 1, |a, n| {
            let call = call(a, 0);
            a.with_expr_comment(call, (n == 0).then_some("@__PURE__"))
        }),
        ("an undefined", 1, |a, n| a.expr(ExprKind::Undefined { is_unit: n == 1 })),
        ("a bigint", 2, |a, n| {
            number(a, Number::BigInt(BigIntLit { positive: n != 1, value: if n == 2 { "3" } else { "2" }.into() }))
        }),
        ("a call", 4, |a, n| {
            let (callee, x, unit) = (var(a, if n == 1 { 2 } else { 1 }), int(a, u32::from(n == 2)), a.expr(ExprKind::Undefined { is_unit: true }));
            let arguments = if n == 3 { a.expr_list(&[unit]) } else { a.expr_list(&[x]) };
            let info = a.call_id(CallInfo { kind: if n == 4 { CallKind::BuiltinRuntime } else { CallKind::Na }, ..CallInfo::default() });
            a.expr(ExprKind::Call(callee, arguments, info))
        }),
        ("a member", 3, |a, n| {
            let (object, name) = (var(a, 1), a.str(if n == 1 { "b" } else { "a" }));
            if n == 3 {
                return a.expr(ExprKind::CamlBlockTag(object, name));
            }
            a.expr(ExprKind::StaticIndex(object, name, FieldPos::new((n != 2).then_some(0))))
        }),
        ("an assignment", 3, |a, n| {
            let (object, name, value) = (var(a, 1), a.str(if n == 1 { "b" } else { "a" }), int(a, u32::from(n == 2)));
            let member = a.expr(ExprKind::StaticIndex(object, name, FieldPos::new((n != 3).then_some(0))));
            a.expr(ExprKind::Bin(BinOp::Eq, member, value))
        }),
        ("an assigned name", 1, |a, n| {
            let (name, value) = (var(a, 2 + n as i32), int(a, 0));
            a.expr(ExprKind::Bin(BinOp::Eq, name, value))
        }),
        ("a block", 3, |a, n| {
            let items = [int(a, 0), int(a, u32::from(n == 1))];
            let (items, tag) = (a.expr_list(&items), a.tag_id(if n == 2 { TagInfo::Extension } else { TagInfo::Tuple }));
            a.expr(ExprKind::CamlBlock(items, if n == 3 { MutableFlag::Mutable } else { MutableFlag::Immutable }, tag))
        }),
        ("an object", 3, |a, n| {
            let (x, y) = (var(a, 1), int(a, 0));
            let name = a.str(if n == 1 { "b" } else { "a" });
            let mut props = vec![(PropName::Lit(name), y), (if n == 2 { PropName::RecordSpread } else { PropName::Spread }, x)];
            if n == 3 {
                props.reverse();
            }
            let props = a.prop_list(&props);
            a.expr(ExprKind::Object(props))
        }),
        ("raw", 1, |a, n| {
            let raw = a.raw_id(JsRawInfo { code: ["g()", "h()"][n as usize].into(), is_stmt: false });
            a.expr(ExprKind::RawJsCode(raw))
        }),
        ("a tagged template", 2, |a, n| {
            let strings = a.tagged_id(vec!["x".into(), if n == 1 { "z" } else { "y" }.into()]);
            let (tag, value) = (var(a, 1), int(a, u32::from(n == 2)));
            let values = a.expr_list(&[value]);
            a.expr(ExprKind::TaggedTemplate(tag, strings, values))
        }),
        ("json", 1, |a, n| {
            let text = a.str(["{\"a\": [1, 2]}", "{\"a\": [1, 3]}"][n as usize]);
            a.expr(ExprKind::JsonLiteral(text))
        }),
        ("a record rest", 1, |a, n| {
            let fields = a.rest_id(vec![RecordRestField { label: ["a", "b"][n as usize].into(), ident: None }]);
            let source = var(a, 1);
            a.expr(ExprKind::RecordRest(fields, source))
        }),
        ("an element", 5, |a, n| {
            let (callee, tag, x) = (var(a, 1), var(a, 2), int(a, u32::from(n == 1)));
            let name = a.str(if n == 2 { "b" } else { "a" });
            let (props, children) = (a.prop_list(&[(PropName::Lit(name), x)]), (n != 3).then(|| a.expr_list(&[tag])));
            let info = JsxInfo { callee, tag, spread: None, props, children, key: (n == 4).then_some(x), multi: n == 5, fragment: false };
            let info = a.jsx_id(info);
            a.expr(ExprKind::Jsx(info))
        }),
        ("a function", 5, |a, n| {
            let body = does(a, u32::from(n == 1));
            let directive = (n == 2).then(|| a.str("\"use strict\""));
            let info = FunInfo { directive, async_: n == 3, return_unit: n == 5, ..header(a, if n == 4 { &[8] } else { &[7] }, body) };
            literal(a, info)
        }),
        ("a method", 1, |a, n| {
            let body = does(a, 0);
            let info = FunInfo { is_method: true, ..header(a, if n == 1 { &[8] } else { &[7] }, body) };
            literal(a, info)
        }),
        ("a declaration", 3, |a, n| {
            let value = call(a, u32::from(n == 1));
            let ident = Ident::new("v7", if n == 2 { 8 } else { 7 }, IdentFlags::NONE);
            let used_stats = if n == 3 { UsedStats::Exported } else { UsedStats::Used };
            let decl = a.var_id(VarDecl { ident, value: Some(value), property: Property::Strict, ident_info: crate::js_ir::IdentInfo { used_stats } });
            doing(a, StmtKind::Variable(decl))
        }),
        ("an if", 3, |a, n| {
            let (test, one, two) = (var(a, if n == 1 { 2 } else { 1 }), does(a, 0), does(a, u32::from(n == 2)));
            let empty = a.empty_block();
            // The same statements, split elsewhere.
            doing(a, if n == 3 { StmtKind::If(test, empty, one) } else { StmtKind::If(test, one, if n == 2 { two } else { empty }) })
        }),
        ("a while", 3, |a, n| {
            let (test, outer) = (call(a, u32::from(n == 1)), label(a, if n == 2 { "inner" } else { "outer" }));
            let leave = a.stmt(if n == 3 { StmtKind::Break(outer) } else { StmtKind::Continue(outer) });
            let body = a.stmt_list(&[leave]);
            doing(a, StmtKind::While(outer, test, body))
        }),
        ("a range", 5, |a, n| {
            let (init, end) = (int(a, u32::from(n == 1)), int(a, 7 + u32::from(n == 2)));
            let ident = id(a, if n == 3 { 8 } else { 7 });
            let direction = if n == 4 { ForDirection::Downto } else { ForDirection::Upto };
            let body = does(a, u32::from(n == 5));
            let range = a.for_range_id(ForRangeInfo { label: None, init: Some(init), end, ident, direction, body });
            doing(a, StmtKind::ForRange(range))
        }),
        ("an iteration", 3, |a, n| {
            let (iterable, ident, body) = (var(a, if n == 1 { 2 } else { 1 }), id(a, if n == 2 { 8 } else { 7 }), does(a, u32::from(n == 3)));
            let of = a.for_of_id(ForOfInfo { label: None, ident, iterable, body });
            doing(a, StmtKind::ForOf(of))
        }),
        ("a switch", 6, |a, n| {
            let (value, one, two, default) = (var(a, 1), does(a, 0), does(a, u32::from(n == 1)), a.empty_block());
            let mut clauses = vec![(0, case(one, n != 2)), (if n == 3 { 5 } else { 4 }, case(two, true))];
            clauses[1].1.comment = (n != 5).then(|| a.str(if n == 6 { "B" } else { "A" }));
            let info = a.int_switch_id(IntSwitchInfo { clauses, default: (n == 4).then_some(default) });
            doing(a, StmtKind::IntSwitch(value, info))
        }),
        ("a switch over tags", 3, |a, n| {
            let (value, one) = (var(a, 1), does(a, 0));
            let tag_type = [SwitchCaseTag::String("a".into()), SwitchCaseTag::String("b".into()), SwitchCaseTag::Null, SwitchCaseTag::String("a".into())][n as usize].clone();
            let mut clause = case(one, true);
            clause.comment = (n == 3).then(|| a.str("A"));
            let info = a.string_switch_id(StringSwitchInfo { clauses: vec![StringClauseInfo { tag_type, clause }], default: None });
            doing(a, StmtKind::StringSwitch(value, info))
        }),
        ("a rest", 2, |a, n| {
            let fields = [("a", 5), (if n == 1 { "c" } else { "b" }, if n == 2 { 8 } else { 6 })];
            let fields = fields.map(|(label, stamp)| RecordRestField {
                label: label.into(),
                ident: Some(Ident::new(format!("v{stamp}").as_str(), stamp, IdentFlags::NONE)),
            });
            let (fields, source) = (a.rest_id(fields.to_vec()), var(a, 1));
            let rest = a.expr(ExprKind::RecordRest(fields, source));
            let ident_info = crate::js_ir::IdentInfo { used_stats: UsedStats::Used };
            let ident = Ident::new("v7", 7, IdentFlags::NONE);
            let decl = a.var_id(VarDecl { ident, value: Some(rest), property: Property::Strict, ident_info });
            doing(a, StmtKind::Variable(decl))
        }),
        ("a try", 4, |a, n| {
            let (body, handler) = (does(a, u32::from(n == 1)), does(a, u32::from(n == 2)));
            let exception = id(a, if n == 3 { 8 } else { 7 });
            let info = a.try_id(TryInfo { body, catch: Some((exception, handler)), finally: (n == 4).then_some(handler) });
            doing(a, StmtKind::Try(info))
        }),
    ];

    /// `v9 = x === null || y === undefined`: whether it prints as one test.
    fn is_one(name: &str, make: Make, n: u32) -> [bool; 2] {
        let mut a = JsArena::new();
        let (x, y) = (make(&mut a, 0), make(&mut a, n));
        let same = crate::js_ir::equal::same_expression(&a, x, y);
        assert_eq!(same, crate::js_ir::equal::same_expression(&a, y, x));
        let (null, undefined) = (a.expr(ExprKind::Null), a.expr(ExprKind::Undefined { is_unit: false }));
        let left = a.expr(ExprKind::Bin(BinOp::EqEqEq, x, null));
        let right = a.expr(ExprKind::Bin(BinOp::EqEqEq, y, undefined));
        let (target, test) = (var(&mut a, 9), a.expr(ExprKind::Bin(BinOp::Or, left, right)));
        let assignment = a.expr(ExprKind::Bin(BinOp::Eq, target, test));
        let statement = a.stmt(StmtKind::Exp(assignment));
        // The new printer's text is the legacy printer's; it keeps the
        // parentheses of raw JavaScript, which `reformat` does not.
        use super::super::super::builder_file::tests::reformatted;
        let (legacy, text) = written(a, vec![statement], false).unwrap();
        let read = |text: &str| reformatted(text).unwrap_or_else(|error| panic!("{name}, difference {n}: {error:?} in {text}"));
        assert_eq!(read(&legacy), read(&text), "{name}, difference {n}");
        assert!(text.contains(" == null") != text.contains("=== undefined"), "{name}: {text}");
        [same, text.contains(" == null")]
    }

    #[test]
    fn a_tree_is_one_with_its_like_only() {
        for (name, changes, make) in TREES {
            assert_eq!(is_one(name, *make, 0), [true; 2], "{name}");
            for n in 1..=*changes {
                assert_eq!(is_one(name, *make, n), [false; 2], "{name}, difference {n}");
            }
        }
    }

    /// With source maps two located nodes are two; `Location.none` is no
    /// location. A comment is compared too.
    #[test]
    fn a_location_and_a_comment_count() {
        let mut a = JsArena::new();
        let locs = [None, Some(LamLoc::NONE), Some(LamLoc::for_test(1)), Some(LamLoc::for_test(2))];
        let calls = locs.map(|loc| {
            let e = call(&mut a, 0);
            // On the node, and below it.
            let outer = a.expr(ExprKind::JsNot(e));
            [a.with_expr_loc(outer, loc), {
                let e = a.with_expr_loc(e, loc);
                a.expr(ExprKind::JsNot(e))
            }]
        });
        for at in [0, 1] {
            let same = |x: usize, y: usize| crate::js_ir::equal::same_expression(&a, calls[x][at], calls[y][at]);
            assert!(same(0, 1) && !same(1, 2) && !same(2, 3) && same(2, 2));
        }
        let (plain, one, two) = (call(&mut a, 0), call(&mut a, 0), call(&mut a, 0));
        let (one, two) = (a.with_expr_comment(one, Some("x")), a.with_expr_comment(two, Some("x")));
        assert!(crate::js_ir::equal::same_expression(&a, one, two) && !crate::js_ir::equal::same_expression(&a, plain, one));
    }

    /// A pair of nodes is one step of an explicit stack: ten times the nodes
    /// take ten times the pairs, and nothing recurses.
    #[test]
    fn a_chain_of_the_js_ir_costs_its_length() {
        let steps = |n: usize| {
            let mut a = JsArena::new();
            let [x, y] = [0, 1].map(|_| (0..n).fold(var(&mut a, 1), |value, _| a.expr(ExprKind::JsNot(value))));
            let (same, steps) = crate::js_ir::equal::same_expression_steps(&a, x, y);
            assert!(same);
            steps
        };
        let run = move || assert_eq!([steps(1_000), steps(10_000)], [1_001, 10_001]);
        std::thread::Builder::new().stack_size(256 * 1024).spawn(run).unwrap().join().unwrap();
    }

    /// The same on the builder, whose nodes have a span.
    #[test]
    fn a_span_counts() {
        let allocator = oxc_allocator::Allocator::default();
        let mut b = Builder::new(&allocator);
        let (names, facts, a) = (Names::default(), Facts::default(), JsArena::new());
        let mut test = |span: Option<u32>, below: bool| {
            let mut value = b.reference(1, 0);
            for level in [true, false] {
                if let Some(at) = span.filter(|_| level == below) {
                    *value.expr.span_mut() = oxc_span::Span::new(at, at);
                }
                if level {
                    value = b.not(value);
                }
            }
            value
        };
        let values = [false, true].map(|below| [None, Some(1), Some(1), Some(2)].map(|span| test(span, below)));
        for [none, one, other, two] in &values {
            for (x, y, same) in [(one, other, true), (none, one, false), (one, two, false)] {
                assert_eq!(
                    b.is_one_tree(
                        &x.expr,
                        &y.expr,
                        &Printed {
                            a: &a,
                            facts: &facts,
                            names: &names,
                            spans: None
                        }
                    ),
                    same
                );
            }
        }
    }

    /// Each located node has a span of its own: two of one position are one.
    #[test]
    fn a_position_counts_and_not_its_span() {
        use crate::{
            intern::StrIdx,
            lambda::LamLocTable,
            location::{Location, Position},
        };
        let mut locations = LamLocTable::located(Arc::new(Default::default()));
        let [first, second] = [0, 5].map(|at| {
            locations.intern(Location::from_positions(
                Position::new(StrIdx(0), 1, 0, at),
                Position::new(StrIdx(0), 1, 0, at + 1),
            ))
        });
        let spans = Spans::new(Arc::new(locations), std::path::Path::new("missing.res"));
        let allocator = oxc_allocator::Allocator::default();
        let mut b = Builder::new(&allocator);
        let (names, facts, a) = (Names::default(), Facts::default(), JsArena::new());
        let [none, one, other, two] = [None, Some(first), Some(first), Some(second)].map(|loc| {
            let mut value = b.reference(1, 0);
            if loc.is_some() {
                b.locate(&mut value, spans.span(loc).unwrap());
            }
            value
        });
        assert_ne!(one.expr.span(), other.expr.span());
        for (x, y, same) in [
            (&one, &other, true),
            (&none, &one, false),
            (&one, &two, false),
            (&none, &none, true),
        ] {
            assert_eq!(
                b.is_one_tree(
                    &x.expr,
                    &y.expr,
                    &Printed {
                        a: &a,
                        facts: &facts,
                        names: &names,
                        spans: Some(&spans)
                    }
                ),
                same
            );
        }
    }

    /// A pair of nodes is one step, and nothing recurses.
    #[test]
    fn a_chain_costs_its_length() {
        let steps = |n: usize| {
            let allocator = oxc_allocator::Allocator::default();
            let mut b = Builder::new(&allocator);
            let mut chains = [b.reference(1, 0), b.reference(1, 0)].map(Some);
            for chain in &mut chains {
                for _ in 0..n {
                    let value = chain.take().unwrap();
                    *chain = Some(b.not(value));
                }
            }
            let [x, y] = chains.map(Option::unwrap);
            let (names, facts) = (Names::default(), Facts::default());
            let from = b.steps;
            assert!(b.is_one_tree(
                &x.expr,
                &y.expr,
                &Printed {
                    a: &JsArena::new(),
                    facts: &facts,
                    names: &names,
                    spans: None
                }
            ));
            b.steps - from
        };
        let run = move || assert_eq!([steps(1_000), steps(10_000)], [1_001, 10_001]);
        std::thread::Builder::new().stack_size(256 * 1024).spawn(run).unwrap().join().unwrap();
    }
}
