//! Tests of slice R5a (CHECKER_REWRITE "R5a as designed").
//!
//! The first part runs today on the old checker and pins what an
//! annotation is translated to: the annotations of [`ANNOTATIONS`], each
//! with the line of the canonical signature that shows the type of
//! `external v: <annotation> = "v"`. The old checker is driven as the R4
//! tests drive it (`r4_tests::old_checker`).
//!
//! The second part is the acceptance tests of R5a-1, ignored until the
//! slice is built. Each names the `todo!` slices it reaches. The new
//! checker's side writes its type table by hand, as the kernel's tests
//! do: the predefined types through `Decls::predefine`, and the two
//! abstract types of [`PRELUDE`] as rows and binders.

use super::decl_oracle::Published;
use super::decl::Decls;
use super::expand::{LOCAL, PLAIN_PARAMS, TypeInfo, TypeTable};
use super::graph::{ARROW, CONSTR, Graph, NONE, TUPLE, Ty, VAR};
use super::r4_tests::{Program, old_checker};
use super::scope::{BinderKind, Key, Namespace, ResolvedKind, Resolved, Scopes};
use super::steps;
use super::unify::Checker;
use super::walk::typetexp::{Annot, AnnotState, Policy};
use super::{Declined, Stop};
use crate::parse_arena::{CoreTypeIdx, ParseArena};
use crate::parser::ast::{CoreTypeDesc, StructureItemDesc};
use crate::parser::{Parser, module};
use std::fmt::Write;

/// The declarations every annotation of the tests may name, beside the
/// predefined types: an abstract type of one parameter and one of two.
const PRELUDE: &str = "type k<'a>\ntype p<'a, 'b>\n";

/// An annotation and the canonical line of `external v: <annotation> =
/// "v"` after [`PRELUDE`], as today's checker prints it (observed;
/// `old_checker_annotations_are_pinned` keeps it observed). In the
/// canonical form `&n(..)` numbers a node that is not a variable and `'n`
/// a variable, each in the order first met; `'n:a` is a variable named
/// `a`.
const ANNOTATIONS: [(&str, &str); 14] = [
    // A constructor without arguments (typetexp.ml:355-391).
    ("int", "value v: &0(int)"),
    // A tuple (350-354).
    ("(int, string)", "value v: &0(tuple(&1(int), &2(string)))"),
    // One arrow node of two parameters; `'a` is one node at both uses
    // (304-321: the second use finds `used_variables`).
    ("(int, 'a) => array<'a>", "value v: &0((&1(int), '0:a) => &2(array<'0:a>))"),
    // `_` is a new variable each time (296-303), and one `_` stands for
    // both parameters of `p`, translated once per parameter (359-363):
    // `'1` and `'2` are two nodes.
    ("k<_> => p<_>", "value v: &0((&1(k<'0>)) => &2(p<'1, '2>))"),
    ("p<'a, k<'a>>", "value v: &0(p<'0:a, &1(k<'0:a>)>)"),
    // A labelled and an optional parameter: the optional one's type is
    // `option` around it (326-331).
    (
        "(~x: int, ~y: string=?) => unit",
        "value v: &0((~x:&1(int), ?y:&2(option<&3(string)>)) => &4(unit))",
    ),
    ("_ => _", "value v: &0(('0) => '1)"),
    ("('a, 'b, 'a)", "value v: &0(tuple('0:a, '1:b, '0:a))"),
    // An arrow in the result of an arrow is its own node.
    (
        "int => (string => float)",
        "value v: &0((&1(int)) => &2((&3(string)) => &4(float)))",
    ),
    (
        "option<list<result<int, 'e>>>",
        "value v: &0(option<&1(list<&2(result<&3(int), '0:e>)>)>)",
    ),
    ("unit => unit", "value v: &0((&1(unit)) => &2(unit))"),
    // An arrow as a parameter, and a tuple inside a constructor.
    (
        "(int => string, k<(int, 'a)>) => 'a",
        "value v: &0((&1((&2(int)) => &3(string)), &4(k<&5(tuple(&6(int), '0:a))>)) => '0:a)",
    ),
    ("p<int, _>", "value v: &0(p<&1(int), '0>)"),
    ("array<array<bool>>", "value v: &0(array<&1(array<&2(bool)>)>)"),
];

/// Annotations today's checker rejects, each with the arm of OCaml that
/// raises (compiler/ml/typetexp.ml). The new checker stops with
/// `Stop::Error` on each.
const REJECTED: [&str; 5] = [
    // `Type_arity_mismatch` (364-369).
    "k<int, int>",
    "int<int>",
    "p<int>",
    // `Unbound_type_constructor` (98-102).
    "missing",
    // `Invalid_variable_name` (308-309).
    "k<'_a>",
];

/// Annotations R5a-1 declines, with the variant (CHECKER_REWRITE 10.5).
const DECLINED: [(&str, Declined); 5] = [
    ("{\"x\": int}", Declined::ObjectType),
    ("[#a | #b]", Declined::PolyVariantType),
    ("module(S)", Declined::PackageType),
    // On the result, and on the parameter's type: a parameter's own
    // attributes are not read (typetexp.ml:326-332).
    ("int => @warning(\"-3\") int", Declined::WarningAttribute),
    ("array<@warnerror(\"+3\") int>", Declined::WarningAttribute),
];

fn external(annotation: &str) -> String {
    format!("{PRELUDE}external v: {annotation} = \"v\"\n")
}

/// The line `value v: ..` of today's checker for an annotation, or `None`
/// when it rejects the program.
fn old_line(annotation: &str) -> Option<String> {
    let text = external(annotation);
    match super::decl_oracle::old_judge(&text) {
        super::decl_oracle::Verdict::Rejected | super::decl_oracle::Verdict::Declined(_) => None,
        super::decl_oracle::Verdict::Accepted(signature) => Some(
            signature
                .lines()
                .find(|line| line.starts_with("value v: "))
                .expect("the external's line")
                .to_string(),
        ),
    }
}

/// Runs today. Every line of [`ANNOTATIONS`] is what today's checker
/// prints, through both drivers of it the tests have.
#[test]
fn old_checker_annotations_are_pinned() {
    for (annotation, line) in ANNOTATIONS {
        assert_eq!(old_line(annotation).as_deref(), Some(line), "{annotation}");
    }
    let source: &'static str = Box::leak(external(ANNOTATIONS[2].0).into_boxed_str());
    let old = old_checker(&Program {
        deps: &[],
        source,
        lines: &[],
        warnings: &[],
    });
    assert!(old.signature.lines().any(|line| line == ANNOTATIONS[2].1));
}

/// Runs today. Today's checker rejects every program of [`REJECTED`].
#[test]
fn old_checker_rejects_the_rejected_annotations() {
    for annotation in REJECTED {
        assert_eq!(old_line(annotation), None, "{annotation}");
    }
}

/// The new checker's side: a checker, scopes with the predefined types
/// in scope 0 and the types of [`PRELUDE`] in scope 1.
struct World {
    c: Checker,
    scopes: Scopes,
    decls: Decls,
    st: AnnotState,
    units: Published,
}

fn world() -> World {
    let mut w = World {
        c: Checker::new(Graph::default(), TypeTable::default()),
        scopes: Scopes::new(),
        decls: Decls::default(),
        st: AnnotState::default(), units: Published::default(),
    };
    w.scopes.enter();
    w.decls.predefine(&mut w.c, &mut w.scopes, &mut w.st);
    w.scopes.enter();
    for (name, arity) in [("k", 1), ("p", 2)] {
        let type_index = w.c.types.rows.len() as u32;
        w.c.types.rows.push(TypeInfo {
            manifest: NONE,
            scope: 0,
            newtype: NONE,
            arity,
            flags: LOCAL,
            reserved: PLAIN_PARAMS,
        });
        let name = w.scopes.names.intern(name);
        let binder =
            w.scopes
                .binders
                .push(Key::new(name, Namespace::Type), type_index, NONE, BinderKind::Type);
        w.scopes.bind(binder);
    }
    w
}

/// Parse `external v: <annotation> = "v"` alone: the arena and the
/// annotation's node.
fn parse(annotation: &str) -> (ParseArena, CoreTypeIdx) {
    let text = format!("external v: {annotation} = \"v\"\n");
    let mut parser = Parser::new("Case.res", &text);
    let structure = module::parse_structure(&mut parser);
    let root = match &structure[0].pstr_desc {
        StructureItemDesc::Pstr_primitive(description) => description.pval_type,
        other => panic!("not an external: {other:?}"),
    };
    (parser.into_arena(), root)
}

fn translate(w: &mut World, arena: &ParseArena, root: CoreTypeIdx, policy: Policy) -> Result<Ty, Stop> {
    Annot {
        c: &mut w.c,
        scopes: &mut w.scopes,
        arena,
        st: &mut w.st,
        units: &mut w.units,
    }
    .transl_type(root, policy)
}

/// The canonical form of a node of the new graph, in the syntax of
/// today's canonical signature for the nodes R5a-1 makes.
fn canon(w: &mut World, root: Ty) -> String {
    fn go(w: &mut World, ty: Ty, out: &mut String, vars: &mut Vec<Ty>, nodes: &mut u32) {
        let ty = w.c.g.repr(ty);
        let node = w.c.g.nodes[ty.0 as usize];
        if node.tag() == VAR {
            let index = vars.iter().position(|&seen| seen == ty).unwrap_or_else(|| {
                vars.push(ty);
                vars.len() - 1
            });
            let _ = write!(out, "'{index}");
            if node.a != NONE {
                let _ = write!(out, ":{}", w.scopes.names.text(super::name_table::Name(node.a)));
            }
            return;
        }
        let _ = write!(out, "&{nodes}(");
        *nodes += 1;
        let arity = node.arity();
        match node.tag() {
            CONSTR => {
                let name = (0..w.scopes.binders.len())
                    .find(|&binder| {
                        w.scopes.binders.kind[binder as usize] == BinderKind::Type
                            && w.scopes.binders.payload[binder as usize] == node.a
                    })
                    .map(|binder| Key(w.scopes.binders.key[binder as usize]).name())
                    .expect("a type with a binder");
                out.push_str(w.scopes.names.text(name));
                assert_eq!(w.c.g.lists[node.b as usize], Ty(NONE), "an empty memo slot");
                if arity != 0 {
                    out.push('<');
                    for at in 0..arity {
                        if at != 0 {
                            out.push_str(", ");
                        }
                        let arg = w.c.g.lists[(node.b + 1 + at) as usize];
                        go(w, arg, out, vars, nodes);
                    }
                    out.push('>');
                }
            }
            TUPLE => {
                out.push_str("tuple(");
                for at in 0..arity {
                    if at != 0 {
                        out.push_str(", ");
                    }
                    let element = w.c.g.lists[(node.b + at) as usize];
                    go(w, element, out, vars, nodes);
                }
                out.push(')');
            }
            ARROW => {
                out.push('(');
                for at in 0..arity {
                    if at != 0 {
                        out.push_str(", ");
                    }
                    let param = w.c.g.params[(node.b + at) as usize];
                    if param.label != NONE {
                        out.push(if param.label & 1 != 0 { '?' } else { '~' });
                        let name = super::name_table::Name(param.label >> 1);
                        out.push_str(w.scopes.names.text(name));
                        out.push(':');
                    }
                    go(w, param.ty, out, vars, nodes);
                }
                out.push_str(") => ");
                go(w, Ty(node.a), out, vars, nodes);
            }
            other => panic!("a node R5a-1 does not make: tag {other}"),
        }
        out.push(')');
    }
    let mut out = String::from("value v: ");
    go(w, root, &mut out, &mut Vec::new(), &mut 0);
    out
}

/// R5a-1. Reaches `Decls::predefine`, `Annot::transl_type`,
/// `Annot::find_type`, `TypeVars::used`, `TypeVars::add_used`,
/// `StrNames::name` (all R5a-1) and no other slice.
///
/// Every annotation of [`ANNOTATIONS`] is translated to the type today's
/// checker gives it, read LIVE from today's checker beside the pinned
/// line. Arms: `_`, a variable (new and used), an arrow (plain, labelled,
/// optional, grouped), a tuple, a constructor (nullary, with arguments,
/// with the repeated `_`).
#[test]
fn annotations_agree_with_todays_checker() {
    for (annotation, line) in ANNOTATIONS {
        let mut w = world();
        let (arena, root) = parse(annotation);
        let ty = translate(&mut w, &arena, root, Policy::Extensible).expect(annotation);
        assert_eq!(canon(&mut w, ty), line, "{annotation}");
        assert_eq!(old_line(annotation).as_deref(), Some(line), "{annotation}");
        assert!(w.st.frames.is_empty() && w.st.values.is_empty(), "{annotation}");
    }
}

/// R5a-1. Reaches the same bodies as `annotations_agree_with_todays_
/// checker`, and no other slice.
///
/// Every node is made at the current level, a variable holds its name
/// and its serial, and the row of every annotation node is written: for
/// `(int, 'a) => array<'a>` the root's row is the arrow, the row of the
/// constructor `array` holds the `Resolved` of the binder of `array`
/// whose payload is the node's type index, and the two uses of `'a` have
/// one node in their rows.
#[test]
fn rows_levels_and_names() {
    let mut w = world();
    w.c.g.begin_def();
    let level = w.c.g.level;
    let (arena, root) = parse("(int, 'a) => array<'a>");
    let first = w.c.g.nodes.len();
    let ty = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    assert!(w.c.g.nodes[first..].iter().all(|node| node.level == level));
    assert_eq!(w.st.rows[root.0 as usize].ty, ty);
    assert_eq!(w.st.rows[root.0 as usize].resolved, NONE);
    let arrow = w.c.g.nodes[ty.0 as usize];
    assert_eq!((arrow.tag(), arrow.arity()), (ARROW, 2));
    let result = w.c.g.nodes[arrow.a as usize];
    assert_eq!((result.tag(), result.arity()), (CONSTR, 1));
    let a = w.c.g.params[(arrow.b + 1) as usize].ty;
    assert_eq!(w.c.g.lists[(result.b + 1) as usize], a);
    let var = w.c.g.nodes[a.0 as usize];
    assert_eq!(var.tag(), VAR);
    assert_eq!(w.scopes.names.text(super::name_table::Name(var.a)), "a");
    assert_eq!(var.b, a.0, "the serial of a variable is its index when made");
    // The rows: exactly one row holds the arrow's result, and it names
    // the binder of `array`.
    let rows: Vec<_> = w.st.rows.iter().filter(|row| row.ty == Ty(arrow.a)).collect();
    assert_eq!(rows.len(), 1);
    let ResolvedKind::Binder(binder) = Resolved(rows[0].resolved).kind() else {
        panic!("a binder")
    };
    assert_eq!(w.scopes.binders.payload[binder.0 as usize], result.a);
    // Two rows hold `'a`: its two uses.
    assert_eq!(w.st.rows.iter().filter(|row| row.ty == a).count(), 2);
    // The used variable is kept for the item, at the location of its
    // first use, until it is forgotten.
    assert_eq!(w.st.vars.used.len(), 1);
    assert_eq!(w.st.vars.used[0].ty, a);
    let name = w.st.vars.used[0].name;
    assert_eq!(w.st.vars.used(name), a);
    w.st.vars.forget_used();
    assert_eq!(w.st.vars.used(name), Ty(NONE));
    assert!(w.st.vars.used.is_empty());
}

/// R5a-1. Reaches the same bodies, and no other slice.
///
/// A variable an item used is one node across two annotations of the
/// item (`used_variables` lives until it is emptied, typetexp.ml:738),
/// and a new node after `forget_used`.
#[test]
fn a_used_variable_lives_until_it_is_forgotten() {
    let mut w = world();
    let (arena1, root1) = parse("'a");
    let (arena2, root2) = parse("k<'a>");
    let first = translate(&mut w, &arena1, root1, Policy::Extensible).unwrap();
    w.st.strs.reset();
    let second = translate(&mut w, &arena2, root2, Policy::Extensible).unwrap();
    let node = w.c.g.nodes[second.0 as usize];
    assert_eq!(w.c.g.lists[(node.b + 1) as usize], first);
    w.st.vars.forget_used();
    // `arena2` is still the arena of the strings: no reset.
    let third = translate(&mut w, &arena2, root2, Policy::Extensible).unwrap();
    let node = w.c.g.nodes[third.0 as usize];
    assert_ne!(w.c.g.lists[(node.b + 1) as usize], first);
}

/// R5a-1. Reaches the same bodies, and no other slice.
///
/// `_` under `Policy::Fixed` is an error (typetexp.ml:300-302); a named
/// variable is not (304-321 has no test of the policy for `Fixed`).
#[test]
fn the_fixed_policy_refuses_only_the_anonymous_variable() {
    let mut w = world();
    let (arena, root) = parse("k<_>");
    assert_eq!(translate(&mut w, &arena, root, Policy::Fixed), Err(Stop::Error));
    assert!(w.st.frames.is_empty() && w.st.values.is_empty());
    w.st.strs.reset();
    let (arena, root) = parse("k<'a>");
    assert!(translate(&mut w, &arena, root, Policy::Fixed).is_ok());
}

/// R5a-1. Reaches the same bodies, and no other slice.
///
/// Every annotation of [`REJECTED`] stops with `Stop::Error`, and today's
/// checker rejects it (live). The arity is tested before an argument is
/// translated (typetexp.ml:364-369 stands before 370): `k<int, missing>`
/// makes no node.
#[test]
fn errors_stop_the_unit() {
    for annotation in REJECTED {
        let mut w = world();
        let (arena, root) = parse(annotation);
        assert_eq!(
            translate(&mut w, &arena, root, Policy::Extensible),
            Err(Stop::Error),
            "{annotation}"
        );
        assert_eq!(old_line(annotation), None, "{annotation}");
        assert!(w.st.frames.is_empty() && w.st.values.is_empty(), "{annotation}");
    }
    let mut w = world();
    let (arena, root) = parse("k<int, missing>");
    let nodes = w.c.g.nodes.len();
    assert_eq!(translate(&mut w, &arena, root, Policy::Extensible), Err(Stop::Error));
    assert_eq!(w.c.g.nodes.len(), nodes);
}

/// R5a-1. Reaches the same bodies, and no other slice.
///
/// Every annotation of [`DECLINED`] stops with its variant when the node
/// is entered, and `Policy::Univars` with `PolyType`.
#[test]
fn unbuilt_annotations_decline() {
    for (annotation, reason) in DECLINED {
        let mut w = world();
        let (arena, root) = parse(annotation);
        assert_eq!(
            translate(&mut w, &arena, root, Policy::Extensible),
            Err(Stop::Declined(reason)),
            "{annotation}"
        );
    }
    let mut w = world();
    let (arena, root) = parse("int");
    assert_eq!(
        translate(&mut w, &arena, root, Policy::Univars),
        Err(Stop::Declined(Declined::PolyType))
    );
}

/// R5a-1. Reaches `Decls::predefine` and no other slice.
///
/// The predefined types have the type indices of `decl::PREDEFINED`, in
/// order, each bound by its name in scope 0 with its arity, `PREDEF`,
/// `PLAIN_PARAMS`, `LOCAL` and `DATATYPE` as the table says; `AnnotState::option` is the
/// index of `option`.
#[test]
fn the_predefined_types_are_rows_and_binders() {
    use super::expand::{DATATYPE, PREDEF};
    // The binders are bound in the scope that is current at the call
    // (scope 0 here), and no scope is entered or left: the log entries are in
    // one active scope. A body that enters a scope of its own fails
    // (seen: 2 active scopes).
    let mut c = Checker::new(Graph::default(), TypeTable::default());
    let mut scopes = Scopes::new();
    let mut st = AnnotState::default();
    let scope = scopes.enter();
    Decls::default().predefine(&mut c, &mut scopes, &mut st);
    assert_eq!(scopes.current, scope);
    assert_eq!(scopes.entered.len(), 1);
    let constructors: Vec<_> = super::decl::PREDEFINED
        .iter()
        .enumerate()
        .flat_map(|(at, declared)| declared.constructors.iter().map(move |(name, _)| (at, *name)))
        .collect();
    // An exception has two binders: as a constructor and as an exception.
    let bound = super::decl::PREDEFINED.len() + constructors.len() + 2 * 9;
    assert_eq!(scopes.log.len(), bound);
    assert_eq!(scopes.binders.len() as usize, bound);
    let mut w = world();
    // Each constructor is the member of its type, and the nine exceptions
    // (compiler/ml/predef.ml:442-458) are no member.
    for (owner, name) in constructors {
        let key = Key::new(w.scopes.names.intern(name), Namespace::Constructor);
        let ResolvedKind::Binder(binder) = w.scopes.find(key).expect(name).item.kind() else {
            panic!("a binder")
        };
        let member = w.scopes.binders.payload[binder.0 as usize];
        let row = w.decls.rows[owner];
        assert!((row.members..row.members + row.member_len).contains(&member), "{name}");
        assert_eq!(w.decls.members[member as usize].name, key.name(), "{name}");
    }
    for name in [
        "Match_failure",
        "Invalid_argument",
        "Failure",
        "JsExn",
        "Not_found",
        "End_of_file",
        "Division_by_zero",
        "Assert_failure",
        "Undefined_recursive_module",
    ] {
        let key = Key::new(w.scopes.names.intern(name), Namespace::Constructor);
        let ResolvedKind::Binder(binder) = w.scopes.find(key).expect(name).item.kind() else {
            panic!("a binder")
        };
        assert_eq!(w.scopes.binders.kind[binder.0 as usize], super::scope::BinderKind::Extension);
    }
    assert_eq!(w.decls.first, super::decl::PREDEFINED.len() as u32);
    for (index, declared) in super::decl::PREDEFINED.iter().enumerate() {
        let name = declared.name;
        let info = w.c.types.info(index as u32);
        assert_eq!(usize::from(info.arity), declared.variance.len(), "{name}");
        assert_eq!(info.reserved & PREDEF, PREDEF, "{name}");
        assert_eq!(info.reserved & PLAIN_PARAMS, PLAIN_PARAMS, "{name}");
        assert_eq!(info.flags & LOCAL, LOCAL, "{name}");
        assert_eq!(info.flags & DATATYPE != 0, declared.datatype, "{name}");
        let key = Key::new(w.scopes.names.intern(name), Namespace::Type);
        let found = w.scopes.find(key).expect(name);
        let ResolvedKind::Binder(binder) = found.item.kind() else {
            panic!("a binder")
        };
        assert_eq!(w.scopes.binders.payload[binder.0 as usize], index as u32);
        if name == "option" {
            assert_eq!(w.st.option, index as u32);
        }
    }
}

/// Declare `name` by hand with two parameters that are ONE generic
/// variable, as `type t<'a, 'b> = int constraint 'a = 'b` leaves them
/// (both `type_params` are one `Tvar`; `TypeTable::constrained` is false
/// for both, compiler/ml/ctype.ml:1517-1523): a row without
/// `PLAIN_PARAMS` and the two parameter nodes in `AnnotState::params`.
fn declare_shared(w: &mut World, name: &str) -> u32 {
    let type_index = w.c.types.rows.len() as u32;
    w.c.types.rows.push(TypeInfo {
        manifest: NONE,
        scope: 0,
        newtype: NONE,
        arity: 2,
        flags: LOCAL,
        reserved: 0,
    });
    let serial = w.c.g.nodes.len() as u32;
    let shared = w.c.g.push(super::graph::Node {
        head: VAR,
        level: super::graph::GENERIC,
        a: NONE,
        b: serial,
    });
    w.st.declared.add(type_index, &[shared, shared]);
    let name = w.scopes.names.intern(name);
    let binder =
        w.scopes
            .binders
            .push(Key::new(name, Namespace::Type), type_index, NONE, BinderKind::Type);
    w.scopes.bind(binder);
    type_index
}

/// The programs of decision 5 (CHECKER_REWRITE 10.2), each with what the
/// OCaml compiler answers (run by the coordinator with the released
/// compiler, each file alone) and, where it refuses, the location:
/// the ARGUMENT's (`sty.ptyp_loc`, typetexp.ml:381-385).
const SHARED_PARAMETERS: [(&str, bool); 6] = [
    // Refused at 2:20-25: "This type string should be an instance of
    // type int".
    ("type t<'a, 'b> = int constraint 'a = 'b\nexternal v: t<int, string> = \"v\"\n", false),
    // Refused at 2:20-25.
    ("type t<'a, 'b> = int constraint 'a = 'b\nlet f = (x: t<int, string>) => x\n", false),
    // Refused at 3:20-25, through an abbreviation.
    (
        "type t<'a, 'b> = int constraint 'a = 'b\ntype u<'x, 'y> = t<'x, 'y>\nlet f = (x: u<int, string>) => x\n",
        false,
    ),
    ("type t<'a, 'b> = int constraint 'a = 'b\nexternal v: t<int, int> = \"v\"\n", true),
    // A phantom type without the constraint.
    ("type t<'a, 'b> = int\nexternal v: t<int, string> = \"v\"\n", true),
    // Refused at 2:15-17: "This type int should be an instance of type
    // list<'a>".
    ("type t<'a> = 'b constraint 'a = list<'b>\nexternal v: t<int> = \"v\"\n", false),
];

/// Runs today. Today's checker accepts and refuses the programs of
/// [`SHARED_PARAMETERS`] as OCaml does.
#[test]
fn old_checker_unifies_arguments_of_shared_parameters() {
    for (program, accepted) in SHARED_PARAMETERS {
        let verdict = super::decl_oracle::old_judge(program);
        assert_eq!(
            matches!(verdict, super::decl_oracle::Verdict::Accepted(_)),
            accepted,
            "{program}"
        );
    }
}

/// R5a-2. Reaches `Annot::unify_params` (R5a-2) and the bodies of R5a-1.
///
/// Decision 5's shared case: with the two parameters of `t` one
/// variable, `t<int, string>` is an error (the second `unify_var` meets
/// a parameter already linked to `int`, ctype.ml:2748-2765; OCaml
/// refuses at the second argument, 2:20-25 of the first program of
/// [`SHARED_PARAMETERS`]), `t<int, int>` is `t<int, int>`, and `t<'x,
/// k<'v>>` makes its two arguments one node: both list slots of the
/// constructor resolve to the `k<'v>` node.
#[test]
fn arguments_of_shared_parameters_are_unified() {
    let mut w = world();
    declare_shared(&mut w, "t");
    let (arena, root) = parse("t<int, string>");
    assert_eq!(translate(&mut w, &arena, root, Policy::Extensible), Err(Stop::Error));
    w.st.strs.reset();
    let (arena, root) = parse("t<int, int>");
    let ty = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    assert_eq!(canon(&mut w, ty), "value v: &0(t<&1(int), &2(int)>)");
    w.st.strs.reset();
    let (arena, root) = parse("t<'x, k<'v>>");
    let ty = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    let node = w.c.g.nodes[ty.0 as usize];
    let first = w.c.g.lists[(node.b + 1) as usize];
    let second = w.c.g.lists[(node.b + 2) as usize];
    assert_eq!(w.c.g.repr(first), w.c.g.repr(second));
    let second = w.c.g.repr(second);
    assert_eq!(w.c.g.nodes[second.0 as usize].tag(), CONSTR);
}

/// R5a-1. Reaches the same bodies as `annotations_agree_with_todays_
/// checker`, and no other slice.
///
/// The level test of an argument (decision 5: `update_level env
/// t1.level t2` of `unify_var`, ctype.ml:2748-2765). `'a` is first used
/// one level deeper than the annotation `k<'a>` that uses it again:
/// the constructor arm lowers it to the annotation's level. Without the
/// `Checker::lower` calls the variable stays one level too high (seen:
/// left 2, right 1).
#[test]
fn an_argument_is_lowered_to_the_annotations_level() {
    let mut w = world();
    let outer = w.c.g.level;
    w.c.g.begin_def();
    let (arena, root) = parse("'a");
    let a = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    assert_eq!(w.c.g.nodes[a.0 as usize].level, outer + 1);
    w.c.g.end_def();
    w.st.strs.reset();
    let (arena, root) = parse("k<'a>");
    let ty = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    let node = w.c.g.nodes[ty.0 as usize];
    assert_eq!(w.c.g.lists[(node.b + 1) as usize], a);
    assert_eq!(w.c.g.nodes[a.0 as usize].level, outer);
    assert_eq!(node.level, outer);
}

/// R5a-1. Reaches the same bodies, and no other slice.
///
/// What a use of a type leaves in the scopes (`find_type`,
/// typetexp.ml:98-107): the binder is marked used (`Env.lookup_type`),
/// and a deprecated type raises one warning ROW at the constructor's
/// name (`check_deprecated .. loc`, 105-106, with `lid.loc`), which is
/// not the whole annotation's location for `k<int>`. Without
/// `Scopes::mark` the used bit stays clear; without `Scopes::use_found`
/// no row is raised (both seen).
#[test]
fn a_use_marks_the_type_and_warns_when_it_is_deprecated() {
    use super::scope::{DEPRECATED, USED, WarningKind};
    let mut w = world();
    let key = Key::new(w.scopes.names.intern("k"), Namespace::Type);
    let found = w.scopes.find(key).unwrap();
    let ResolvedKind::Binder(binder) = found.item.kind() else {
        panic!("a binder")
    };
    w.scopes.binders.used[binder.0 as usize] |= DEPRECATED;
    assert_eq!(w.scopes.binders.used[binder.0 as usize] & USED, 0);
    let (arena, root) = parse("k<int>");
    translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    assert_eq!(w.scopes.binders.used[binder.0 as usize] & USED, USED);
    assert_eq!(w.scopes.warnings.len(), 1);
    let warning = w.scopes.warnings[0];
    assert_eq!(warning.kind, WarningKind::Deprecated);
    assert_eq!(warning.a, found.item.0);
    let CoreTypeDesc::Ptyp_constr((lid, _)) = &arena.get_core_type(root).ptyp_desc else {
        panic!("a constructor")
    };
    assert_eq!(warning.loc, lid.loc.0);
    assert_ne!(warning.loc, arena.get_core_type(root).ptyp_loc.0);
}

/// R5a-1. Reaches the same bodies, and no other slice.
///
/// A used variable keeps the location of its FIRST use
/// (`Tbl.add name (v, styp.ptyp_loc)`, typetexp.ml:316-317, runs only
/// when the name is new): for `('a, 'a)` it is the first component's.
/// A body that stores the location again at the second use fails (seen).
#[test]
fn a_used_variable_keeps_its_first_location() {
    let mut w = world();
    let (arena, root) = parse("('a, 'a)");
    translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    let CoreTypeDesc::Ptyp_tuple(list) = &arena.get_core_type(root).ptyp_desc else {
        panic!("a tuple")
    };
    let components = arena.type_list(*list);
    let (first, second) = (
        arena.get_core_type(components[0]).ptyp_loc.0,
        arena.get_core_type(components[1]).ptyp_loc.0,
    );
    assert_ne!(first, second);
    assert_eq!(w.st.vars.used.len(), 1);
    assert_eq!(w.st.vars.used[0].loc, first);
}

/// R5a-1. Reaches the same bodies, and no other slice.
///
/// `validate_name` (typetexp.ml:224-231): a variable whose name starts
/// with neither `_` nor an ASCII letter is made WITHOUT a name
/// (`newvar ?name:(validate_name name)`), and is still found by its name
/// at its next use (`Tbl.add name`, 316-317, has the name as written).
/// A source program can write one: `'\"1a"` parses to a variable named
/// `1a` (observed with the parser of this repository). Today's checker
/// is NOT the judge here: it prints `'0:1a`, keeping the name
/// (observed), where OCaml's lines drop it; this was not put to the
/// OCaml compiler.
#[test]
fn a_variable_with_an_invalid_name_has_no_name() {
    let mut w = world();
    let (arena, root) = parse("'\\\"1a\" => '\\\"1a\"");
    let ty = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    assert_eq!(canon(&mut w, ty), "value v: &0(('0) => '0)");
    assert_eq!(w.st.vars.used.len(), 1);
    assert_eq!(w.scopes.names.text(w.st.vars.used[0].name), "1a");
}

/// The steps of translating one annotation in a new world.
fn steps_of(annotation: &str) -> u64 {
    let mut w = world();
    let (arena, root) = parse(annotation);
    let mut result = Err(Stop::Error);
    let steps = steps::scope(|| result = translate(&mut w, &arena, root, Policy::Extensible));
    result.expect("the annotation translates");
    steps
}

/// The relation every step test asserts between 1,000 and 10,000
/// elements: linear, and counted at all.
fn linear(shape: &str, make: impl Fn(usize) -> String, per_element: u64) {
    let (small, large) = (steps_of(&make(1_000)), steps_of(&make(10_000)));
    assert!(small >= 1_000, "{shape}: {small} steps at 1,000");
    assert!(large <= 11 * small, "{shape}: {small} at 1,000, {large} at 10,000");
    assert!(
        large <= per_element * 10_000 + 100,
        "{shape}: {large} steps at 10,000, more than {per_element} an element"
    );
}

/// R5a-1. Reaches the same bodies as `annotations_agree_with_todays_
/// checker`, and no other slice.
///
/// The loop over the components of a tuple: `(int, int, ..)` of n
/// components. At most 4 steps a component, the price of a constructor
/// without arguments: its node, `Scopes::find`, `Scopes::use_found`,
/// `Scopes::mark` (measured on the prototype: 40,001 at 10,000).
#[test]
fn a_tuple_of_ten_thousand() {
    linear("tuple", |n| format!("({})", vec!["int"; n].join(", ")), 4);
}

/// R5a-1. Same bodies. The loop over the parameters of one arrow:
/// `(int, int, ..) => int` of n parameters, one arrow node; 4 steps a
/// parameter as in `a_tuple_of_ten_thousand` (measured: 40,005).
#[test]
fn an_arrow_of_ten_thousand_parameters() {
    linear("arrow", |n| format!("({}) => int", vec!["int"; n].join(", ")), 4);
}

/// R5a-1. Same bodies. The two stacks, 10,000 deep: `k<k<..k<int>..>>`.
/// The translation runs on a thread of 2 MB of stack (the standard of
/// 6.0): a recursive translation overflows it. The PARSE of the text runs
/// outside that thread, on a large stack: the parser is recursive and is
/// not what this test measures.
#[test]
fn a_constructor_nested_ten_thousand_deep() {
    let steps_at = |n: usize| {
        let annotation = format!("{}int{}", "k<".repeat(n), ">".repeat(n));
        let (arena, root) = std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn(move || parse(&annotation))
            .unwrap()
            .join()
            .unwrap();
        std::thread::Builder::new()
            .stack_size(2 << 20)
            .spawn(move || {
                let mut w = world();
                let mut result = Err(Stop::Error);
                let steps =
                    steps::scope(|| result = translate(&mut w, &arena, root, Policy::Extensible));
                result.expect("the annotation translates");
                steps
            })
            .unwrap()
            .join()
            .unwrap()
    };
    let (small, large) = (steps_at(1_000), steps_at(10_000));
    assert!(small >= 1_000, "{small} steps at 1,000");
    assert!(large <= 11 * small, "{small} at 1,000, {large} at 10,000");
    // 5 a level: the 4 of a constructor and the level test of its
    // argument (measured on the prototype: 50,004 at 10,000).
    assert!(large <= 5 * 10_000 + 100, "{large} steps at 10,000");
}

/// R5a-1. Same bodies. The lookup of a used variable: `('a, 'a, ..)` of n
/// uses of one variable is ONE variable node (the n list slots of the
/// tuple are one handle) and 1 step a use: the use is entered, and the
/// lookup is a load. Seen to fail on a body that enters every child
/// twice (20,001 steps at 10,000).
#[test]
fn ten_thousand_uses_of_one_variable() {
    linear("uses", |n| format!("({})", vec!["'a"; n].join(", ")), 1);
    let mut w = world();
    let (arena, root) = parse(&format!("({})", vec!["'a"; 10_000].join(", ")));
    let first = w.c.g.nodes.len();
    let ty = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    let made = &w.c.g.nodes[first..];
    assert_eq!(made.iter().filter(|node| node.tag() == VAR).count(), 1);
    assert_eq!(made.len(), 2, "one variable and one tuple");
    let tuple = w.c.g.nodes[ty.0 as usize];
    let slots = &w.c.g.lists[tuple.b as usize..(tuple.b + tuple.arity()) as usize];
    assert_eq!(slots.len(), 10_000);
    assert!(slots.iter().all(|&slot| slot == slots[0]));
}

/// R5a-1. Same bodies. n DISTINCT variables in one tuple: the head table
/// by `Name` answers each in one load, 1 step a variable. A
/// `TypeVars::used` that scans its rows is quadratic: seen to fail here
/// (a scanning body that counts a step a row gave 50 million steps at
/// 10,000). The structure is read too: after the translation every used
/// variable's head is its own row, and forgetting takes each head back.
#[test]
fn distinct_variables_are_linear() {
    let distinct = |n: usize| {
        format!(
            "({})",
            (0..n).map(|i| format!("'v{i}")).collect::<Vec<_>>().join(", ")
        )
    };
    linear("distinct variables", distinct, 2);
    let n = 10_000;
    let annotation = distinct(n);
    let mut w = world();
    let (arena, root) = parse(&annotation);
    translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    assert_eq!(w.st.vars.used.len(), n);
    for (row, used) in w.st.vars.used.iter().enumerate() {
        assert_eq!(w.st.vars.heads[used.name.0 as usize], row as u32);
    }
    let steps = steps::scope(|| w.st.vars.forget_used());
    assert!(steps <= n as u64 + 1);
    assert!(w.st.vars.heads.iter().all(|&head| head == NONE));
}

/// Every ignored test of this file names its slice as `R5a-<n> build`,
/// and its doc comment names no slice after its own: the slices are one
/// line (CHECKER_REWRITE 10.7), so "after" is a greater number. The
/// number of ignored tests is not pinned: each slice removes its own.
#[test]
fn ignored_tests_name_the_slices_they_reach() {
    let lines: Vec<&str> = include_str!("r5a_tests.rs").lines().collect();
    let slice_of = |text: &str| -> Vec<u32> {
        let mut found = Vec::new();
        let mut rest = text;
        while let Some(at) = rest.find("R5a-") {
            let digits: String = rest[at + 4..].chars().take_while(char::is_ascii_digit).collect();
            if let Ok(number) = digits.parse() {
                found.push(number);
            }
            rest = &rest[at + 4..];
        }
        found
    };
    // The scanner is checked on a line of its own.
    assert_eq!(slice_of("reaches R5a-2 and R5a-10"), [2, 10]);
    for (at, line) in lines.iter().enumerate() {
        let line = line.trim_start();
        if !line.starts_with("#[ignore") {
            continue;
        }
        let own = line
            .strip_prefix("#[ignore = \"R5a-")
            .and_then(|rest| rest.strip_suffix(" build\"]"))
            .and_then(|number| number.parse::<u32>().ok())
            .unwrap_or_else(|| panic!("line {}: an ignore that names no slice", at + 1));
        // The doc comment above: the lines back to the first that is not
        // a doc comment or an attribute.
        let mut doc = at;
        while doc > 0 && {
            let above = lines[doc - 1].trim_start();
            above.starts_with("///") || above.starts_with("#[")
        } {
            doc -= 1;
        }
        let named: Vec<u32> = lines[doc..at].iter().flat_map(|line| slice_of(line)).collect();
        assert!(named.contains(&own), "line {}: the doc does not name R5a-{own}", at + 1);
        assert!(
            named.iter().all(|&slice| slice <= own),
            "line {}: a test of R5a-{own} names a later slice",
            at + 1
        );
    }
}
