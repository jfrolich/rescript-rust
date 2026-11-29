//! Tests of slice R5a-2 (CHECKER_REWRITE 10.12): aliases, universal
//! variables, `globalize`, `transl_simple_type`, `transl_type_scheme`,
//! `unify_params`.
//!
//! The first part runs today on today's checker and pins what it answers
//! for every program the second part judges; where the OCaml compiler
//! answers otherwise the constant says so and the test of the new checker
//! follows OCaml. The second part is the acceptance tests of R5a-2,
//! ignored until the slice is built; each names the `todo!` slices it
//! reaches. The new checker's side writes its type table by hand, as
//! `r5a_tests` does.
//!
//! A polymorphic type (`'a. t`) stands in an object field and in a record
//! field. An object declines in R5a and a record is R5a-4's, so the new
//! side reaches the arm through the parse tree of a record field:
//! `type r = {m: <annotation>}` is parsed and the field's annotation
//! node is translated ([`parse_field`]).

use super::decl::Decls;
use super::decl_oracle::{Verdict, old_judge};
use super::expand::{ABBREV, LOCAL, Manifest, PLAIN_PARAMS, TypeInfo, TypeTable};
use super::graph::{ARROW, CONSTR, GENERIC, Graph, NONE, Node, TUPLE, Ty, VAR};
use super::name_table::Name;
use super::scope::{BinderKind, Key, Namespace, Scopes};
use super::segment::{EXTENDED, ExtraDescriptor};
use super::steps;
use super::unify::Checker;
use super::walk::typetexp::{Annot, AnnotState, Policy};
use super::{Declined, Stop};
use crate::parse_arena::{CoreTypeIdx, ParseArena};
use crate::parser::ast::{StructureItemDesc, TypeKind};
use crate::parser::{Parser, module};
use std::fmt::Write;

/// The types of the hand-written table, as source for today's checker:
/// `k` and `p` abstract, `id` the identity abbreviation, `ph` a phantom
/// abbreviation, `sh` with two parameters that are one variable, `cl`
/// with a parameter that is not a variable.
const PRELUDE: &str = "type k<'a>\ntype p<'a, 'b>\ntype id<'a> = 'a\ntype ph<'a> = int\n\
type sh<'a, 'b> = int constraint 'a = 'b\ntype cl<'a> = 'b constraint 'a = list<'b>\n";

/// An annotation with an alias and the canonical line of `external v:
/// <annotation> = "v"` after [`PRELUDE`], as today's checker prints it
/// (observed; `old_checker_aliases_are_pinned` keeps it observed). `@n`
/// is a second visit of the node numbered `&n`. The OCaml compiler was
/// put the first, the fourth and the eighth (the coordinator's run:
/// `(array<'a>, array<'a>) => 'a`; a variable written `'\"1a"` has no
/// name and the alias gives its proxy the name unchecked); the others
/// follow compiler/ml/typetexp.ml:394-428 and today's checker.
const ALIASES: [(&str, &str); 10] = [
    // The alias's variable is linked to the aliased type (`unify_var t
    // ty`, 412): both uses are one node.
    ("(array<'a> as 'b, 'b) => 'a", "value v: &0((&1(array<'0:a>), @1) => '0:a)"),
    ("(int as 'a, 'a) => 'a", "value v: &0((&1(int), @1) => @1)"),
    // The name is used first: the first branch (396-407), `unify_var`
    // of the used variable's node.
    ("('a, int as 'a) => 'a", "value v: &0((&1(int), @1) => @1)"),
    // An unnamed variable gets the alias as its name (417-426).
    ("(_ as 'a, 'a) => int", "value v: &0(('0:a, '0:a) => &1(int))"),
    // A named one keeps its own.
    ("('a as 'b, 'b) => 'a", "value v: &0(('0:a, '0:a) => '0:a)"),
    ("(('a as 'b) as 'c, 'c) => 'b", "value v: &0(('0:a, '0:a) => '0:a)"),
    ("((int, 'a) as 'b, 'b) => 'a", "value v: &0((&1(tuple(&2(int), '0:a)), @1) => '0:a)"),
    // No `validate_name` for the proxy's name (417-422).
    ("(_ as '\\\"1a\", '\\\"1a\") => int", "value v: &0(('0:1a, '0:1a) => &1(int))"),
    (
        "(int as 'a, string as 'b, ('a, 'b)) => int",
        "value v: &0((&1(int), &2(string), &3(tuple(@1, @2))) => &4(int))",
    ),
    ("(k<_> as 'a, p<'a, 'a>) => int", "value v: &0((&1(k<'0>), &2(p<@1, @1>)) => &3(int))"),
];

/// Annotations both compilers refuse with `Alias_type_mismatch`
/// (typetexp.ml:403-406, 413-416): the alias's variable is bound to
/// another type already. OCaml: `('a, int as 'a, string as 'a) => int`
/// is refused at 1:29-40.
const ALIAS_CLASHES: [&str; 2] = ["('a, int as 'a, string as 'a) => int", "(int as 'a, string as 'a) => int"];

/// Self-aliases the OCAML compiler refuses ("This alias is bound to type
/// array<'a> but is used as an instance of type 'a", "The type variable
/// 'a occurs inside array<'a>"): the alias's variable is entered before
/// the aliased type is translated (409-411), so `'b` inside is the
/// variable itself, and `unify_var` (compiler/ml/ctype.ml:2748-2765)
/// takes `Tvar _, Tconstr _ when deep_occur t1 t2 -> unify` or `occur`.
/// Today's checker accepted each of them until its alias arm was
/// corrected (the pull request "An alias that names itself below a
/// constructor is refused, as in OCaml"); since then it refuses them
/// too, and `old_checker_self_aliases_are_pinned` keeps that observed.
/// The first five were put to OCaml by the coordinator; `k<'b> as 'b`
/// (an abstract type) follows from the same lines and is listed in the
/// pull request as a program to run.
const SELF_ALIASES_OCAML_REFUSES: [&str; 6] = [
    "(array<'b> as 'b) => int",
    "((int, 'b) as 'b) => int",
    "(('b => int) as 'b) => int",
    "(option<'b> as 'b) => int",
    "(array<array<'b>> as 'b) => int",
    "(k<'b> as 'b) => int",
];

/// A record field's annotation and its `label m ..:` type in the
/// canonical signature of `type r = {m: <annotation>}` after
/// [`PRELUDE`], as today's checker prints it (observed), or `None` when
/// today's checker refuses the declaration. OCaml agrees on the forms
/// the coordinator ran as object fields: a universal variable that does
/// not occur is dropped from the list (`'a 'b. 'a => int` prints `'a.
/// 'a => int`), `'a. (int as 'a) => int` is refused with "The universal
/// type variable 'a cannot be generalized: it is not a variable", and
/// `'a. ('a as 'b) => 'b` is accepted.
const FIELDS: [(&str, Option<&str>); 12] = [
    ("'a. 'a => 'a", Some("&0(poly[!0:a] &1((!0:a) => !0:a))")),
    // typetexp.ml:556-567: only a variable that occurs is bound.
    ("'a 'b. 'a => int", Some("&0(poly[!0:a] &1((!0:a) => &2(int)))")),
    ("'a 'b. ('b, 'a)", Some("&0(poly[!0:a, !1:b] &1(tuple(!1:b, !0:a)))")),
    // `List.assoc` finds the first of two variables of one name (308).
    ("'a 'a. 'a => 'a", Some("&0(poly[!0:a] &1((!0:a) => !0:a))")),
    // A field without a binder is no `Ptyp_poly`: the type itself.
    ("int => int", Some("&0((&1(int)) => &2(int))")),
    ("'a. array<'a> => k<'a>", Some("&0(poly[!0:a] &1((&2(array<!0:a>)) => &3(k<!0:a>)))")),
    // The silent skip of `globalize_used_variables` (712-717): accepted
    // by both compilers.
    ("'a. ('a as 'b) => 'b", Some("&0(poly[!0:a] &1((!0:a) => !0:a))")),
    // `Cannot_quantify` (565): bound to a type.
    ("'a. (int as 'a) => int", None),
    // `Cannot_quantify`: the second variable's proxy is the first's
    // universal variable.
    ("'a 'b. ('a as 'b) => int", None),
    // `Unbound_type_variable` under the fixed policy (721-722).
    ("'a. 'a => 'b", None),
    // `Unbound_type_variable "_"` under the fixed policy (299-300).
    ("'a. 'a => _", None),
    ("'a. missing<'a>", None),
];

/// The coordinator's object programs, pinned on today's checker (it
/// agrees with OCaml on each): the alias of a universal variable, the
/// universal variable left outside its binder (field `n` holds the
/// universal variable of `m`), `Cannot_quantify`, the dropped variable,
/// and the outer `'a` beside the universal one.
const OBJECT_PROGRAMS: [(&str, Option<&str>); 5] = [
    (
        "{\"m\": 'a. ('a as 'b) => 'b} => int",
        Some("value v: &0((&1(object{&2(m[Immutable]: &3(poly[!0:a] &4((!0:a) => !0:a)); &5(nil))})) => &6(int))"),
    ),
    (
        "{\"m\": 'a. ('a as 'c) => int, \"n\": 'c} => int",
        Some(
            "value v: &0((&1(object{&2(m[Immutable]: &3(poly[!0:a] &4((!0:a) => &5(int))); &6(n[Immutable]: &7(poly[] !0:a); &8(nil)))})) => &9(int))",
        ),
    ),
    ("{\"m\": 'a. (int as 'a) => int} => int", None),
    (
        "{\"m\": 'a 'b. 'a => int} => int",
        Some("value v: &0((&1(object{&2(m[Immutable]: &3(poly[!0:a] &4((!0:a) => &5(int))); &6(nil))})) => &7(int))"),
    ),
    (
        "('a, {\"m\": 'a. 'a => 'a}) => 'a",
        Some("value v: &0(('0:a, &1(object{&2(m[Immutable]: &3(poly[!1:a] &4((!1:a) => !1:a)); &5(nil))})) => '0:a)"),
    ),
];

/// Annotations over the two types of [`PRELUDE`] without
/// `PLAIN_PARAMS`, with the line today's checker prints or `None` when
/// it refuses (observed). OCaml was put the refusals and `sh<int, int>`
/// (decision 5's programs); the lines of the others are today's
/// checker's and are listed in the pull request as programs to run.
const PARAMETERS: [(&str, Option<&str>); 8] = [
    ("sh<int, string>", None),
    ("sh<int, int>", Some("value v: &0(sh<&1(int), @1>)")),
    // The second `unify_var` meets a parameter linked to the first
    // argument (ctype.ml:2748-2765): the two arguments are one node.
    ("sh<'x, array<'v>>", Some("value v: &0(sh<&1(array<'0:v>), @1>)")),
    ("(sh<'x, 'y>, 'x) => 'y", Some("value v: &0((&1(sh<'0:y, '0:y>), '0:y) => '0:y)")),
    ("cl<int>", None),
    ("cl<list<int>>", Some("value v: &0(cl<&1(list<&2(int)>)>)")),
    // The parameter's instance is not a variable: `unify` (2765), and
    // the argument is bound to an instance of `list<'b>` without a name.
    ("cl<'x> => 'x", Some("value v: &0((&1(cl<&2(list<'0>)>)) => @2)")),
    ("cl<_>", Some("value v: &0(cl<&1(list<'0>)>)")),
];

fn external(annotation: &str) -> String {
    format!("{PRELUDE}external v: {annotation} = \"v\"\n")
}

fn field(annotation: &str) -> String {
    format!("{PRELUDE}type r = {{m: {annotation}}}\n")
}

/// The line of today's checker that starts with `prefix`, without the
/// prefix, or `None` when it rejects the program.
fn old_line(program: &str, prefix: &str) -> Option<String> {
    match old_judge(program) {
        Verdict::Rejected => None,
        Verdict::Accepted(signature) => Some(
            signature
                .lines()
                .find_map(|line| line.trim_start().strip_prefix(prefix))
                .unwrap_or_else(|| panic!("no line {prefix:?} in\n{signature}"))
                .to_string(),
        ),
    }
}

const LABEL: &str = "label m runtime=None Immutable optional=false: ";

/// Runs today. Every line of [`ALIASES`] is what today's checker prints,
/// and it refuses [`ALIAS_CLASHES`].
#[test]
fn old_checker_aliases_are_pinned() {
    for (annotation, line) in ALIASES {
        let old = old_line(&external(annotation), "value v: ").map(|line| format!("value v: {line}"));
        assert_eq!(old.as_deref(), Some(line), "{annotation}");
    }
    for annotation in ALIAS_CLASHES {
        assert_eq!(old_judge(&external(annotation)), Verdict::Rejected, "{annotation}");
    }
}

/// Runs today. Today's checker refuses every program of
/// [`SELF_ALIASES_OCAML_REFUSES`], and through an abbreviation it
/// answers as OCAML does (the coordinator's run: `id<'b> as 'b` prints
/// `'a => int`, `p<'b> as 'b` with a phantom `p` prints `(p<'a> as 'a)
/// => int`).
#[test]
fn old_checker_self_aliases_are_pinned() {
    for annotation in SELF_ALIASES_OCAML_REFUSES {
        assert_eq!(old_judge(&external(annotation)), Verdict::Rejected, "{annotation}");
    }
    assert_eq!(
        old_line(&external("(id<'b> as 'b) => int"), "value v: ").as_deref(),
        Some(SELF_ALIAS_IDENTITY)
    );
    assert_eq!(
        old_line(&external("(ph<'b> as 'b) => int"), "value v: ").as_deref(),
        Some(SELF_ALIAS_PHANTOM)
    );
}

/// `(id<'b> as 'b) => int` and `(ph<'b> as 'b) => int` in the canonical
/// text (observed on today's checker).
const SELF_ALIAS_IDENTITY: &str = "&0(('0:b) => &1(int))";
const SELF_ALIAS_PHANTOM: &str = "&0((&1(ph<@1>)) => &2(int))";

/// Runs today. Every row of [`FIELDS`] and of [`OBJECT_PROGRAMS`] is
/// what today's checker answers.
#[test]
fn old_checker_polymorphic_types_are_pinned() {
    for (annotation, line) in FIELDS {
        assert_eq!(old_line(&field(annotation), LABEL).as_deref(), line, "{annotation}");
    }
    for (annotation, line) in OBJECT_PROGRAMS {
        let old = old_line(&external(annotation), "value v: ").map(|line| format!("value v: {line}"));
        assert_eq!(old.as_deref(), line, "{annotation}");
    }
}

/// Runs today. Every row of [`PARAMETERS`] is what today's checker
/// answers.
#[test]
fn old_checker_parameters_are_pinned() {
    for (annotation, line) in PARAMETERS {
        let old = old_line(&external(annotation), "value v: ").map(|line| format!("value v: {line}"));
        assert_eq!(old.as_deref(), line, "{annotation}");
    }
}

/// Runs today. The programs of `globalize_used_variables` and of
/// `transl_type_scheme`: under the fixed policy of a record field and of
/// a constructor argument an unbound variable is refused (OCaml: `type t
/// = {x: ('b, 'a)}` at 1:20, the variable `'a`, the FIRST in the order
/// of the names; `type t = A(('zz, 'b, 'a))` at 1:23); a declared
/// parameter is found; a parameter bound to a type by a field's alias
/// is accepted (the second unification, 727-733, binds the parameter:
/// the declaration's parameter prints as `int`), and bound to two types
/// by two fields it is refused (`Type_mismatch`, 733). The last three
/// were not put to OCaml: listed in the pull request. An external's
/// variables are generalized.
#[test]
fn old_checker_globalize_programs_are_pinned() {
    assert_eq!(old_judge("type t = {x: ('b, 'a)}\n"), Verdict::Rejected);
    assert_eq!(old_judge("type t = A(('zz, 'b, 'a))\n"), Verdict::Rejected);
    assert!(matches!(old_judge("type t<'a, 'b> = {x: ('b, 'a)}\n"), Verdict::Accepted(_)));
    assert_eq!(old_line("type t<'a> = {x: int as 'a}\n", "params ").as_deref(), Some("[&0(int)] arity=1 Public immediate=false Boxed"));
    assert!(matches!(old_judge("type t<'a> = {x: int as 'a, y: int as 'a}\n"), Verdict::Accepted(_)));
    assert_eq!(old_judge("type t<'a> = {x: int as 'a, y: string as 'a}\n"), Verdict::Rejected);
    assert_eq!(
        old_line("type t = {x: (int as 'c, 'c)}\n", "label x runtime=None Immutable optional=false: ").as_deref(),
        Some("&0(tuple(&1(int), @1))")
    );
    assert_eq!(
        old_line("external v: ('a, 'a) => 'b = \"v\"\n", "value v: ").as_deref(),
        Some("&0(('0:a, '0:a) => '1:b)")
    );
    // `f(1, 2)` and `f("a", "b")` both type: the scheme is generalized.
    let uses = "external f: ('a, 'a) => 'b = \"f\"\nlet a: int = f(1, 2)\nlet b: string = f(\"a\", \"b\")\n";
    assert!(matches!(old_judge(uses), Verdict::Accepted(_)));
}

/// The new checker's side: a checker, scopes with the predefined types
/// in scope 0 and the types of [`PRELUDE`] in scope 1.
struct World {
    c: Checker,
    scopes: Scopes,
    decls: Decls,
    st: AnnotState,
    /// The type indices of `sh` and `cl`.
    sh: u32,
    cl: u32,
}

fn var_at(c: &mut Checker, level: u32) -> Ty {
    let serial = c.g.nodes.len() as u32;
    c.g.push(Node { head: VAR, level, a: NONE, b: serial })
}

fn constr_at(c: &mut Checker, level: u32, type_index: u32, args: &[Ty]) -> Ty {
    let b = c.g.lists.len() as u32;
    c.g.lists.push(Ty(NONE));
    c.g.lists.extend_from_slice(args);
    c.g.push(Node { head: CONSTR | (args.len() as u32) << 8, level, a: type_index, b })
}

/// A row and a binder for `name`; the type index.
fn declare(w: &mut World, name: &str, arity: u16, reserved: u8) -> u32 {
    let type_index = w.c.types.rows.len() as u32;
    w.c.types.rows.push(TypeInfo { manifest: NONE, scope: 0, newtype: NONE, arity, flags: LOCAL, reserved });
    let name = w.scopes.names.intern(name);
    let binder = w.scopes.binders.push(Key::new(name, Namespace::Type), type_index, NONE, BinderKind::Type);
    w.scopes.bind(binder);
    type_index
}

/// Make `type_index` an abbreviation of `body` over `params`, all
/// generic (as `expand::tests::abbreviation`).
fn abbreviation(w: &mut World, type_index: u32, params: &[Ty], body: Ty) {
    let c = &mut w.c;
    let b = c.g.lists.len() as u32;
    c.g.lists.extend_from_slice(params);
    c.g.lists.push(body);
    let root = c.g.push(Node { head: TUPLE | (params.len() as u32 + 1) << 8, level: GENERIC, a: 0, b });
    let template = c.g.capture(root);
    let first = c.types.roots.len() as u32;
    for &param in params {
        let reference = Ty(c.g.forward[param.0 as usize].target);
        c.types.roots.push(reference);
    }
    c.types.manifests.push(Manifest { template, params: first, body: Ty(c.g.forward[body.0 as usize].target) });
    let row = &mut c.types.rows[type_index as usize];
    row.manifest = c.types.manifests.len() as u32 - 1;
    row.flags |= ABBREV;
}

/// The declared parameters of a type without `PLAIN_PARAMS`.
fn parameters(w: &mut World, type_index: u32, params: &[Ty]) {
    w.st.params_of.resize(type_index as usize + 1, NONE);
    w.st.params_of[type_index as usize] = w.st.params.len() as u32;
    w.st.params.extend_from_slice(params);
}

fn world() -> World {
    let mut w = World {
        c: Checker::new(Graph::default(), TypeTable::default()),
        scopes: Scopes::new(),
        decls: Decls::default(),
        st: AnnotState::default(),
        sh: NONE,
        cl: NONE,
    };
    w.scopes.enter();
    w.decls.predefine(&mut w.c, &mut w.scopes, &mut w.st);
    w.scopes.enter();
    declare(&mut w, "k", 1, PLAIN_PARAMS);
    declare(&mut w, "p", 2, PLAIN_PARAMS);
    // `type id<'a> = 'a`.
    let id = declare(&mut w, "id", 1, PLAIN_PARAMS);
    let a = var_at(&mut w.c, GENERIC);
    abbreviation(&mut w, id, &[a], a);
    // `type ph<'a> = int`.
    let ph = declare(&mut w, "ph", 1, PLAIN_PARAMS);
    let a = var_at(&mut w.c, GENERIC);
    let int = constr_at(&mut w.c, GENERIC, 0, &[]);
    abbreviation(&mut w, ph, &[a], int);
    // `type sh<'a, 'b> = int constraint 'a = 'b`: both parameters are
    // one generic variable.
    w.sh = declare(&mut w, "sh", 2, 0);
    let shared = var_at(&mut w.c, GENERIC);
    let int = constr_at(&mut w.c, GENERIC, 0, &[]);
    let sh = w.sh;
    abbreviation(&mut w, sh, &[shared, shared], int);
    parameters(&mut w, sh, &[shared, shared]);
    // `type cl<'a> = 'b constraint 'a = list<'b>`: the parameter is the
    // generic node `list<'b>`.
    w.cl = declare(&mut w, "cl", 1, 0);
    let b = var_at(&mut w.c, GENERIC);
    let list = PREDEFINED_LIST;
    let param = constr_at(&mut w.c, GENERIC, list, &[b]);
    let cl = w.cl;
    abbreviation(&mut w, cl, &[param], b);
    parameters(&mut w, cl, &[param]);
    w
}

/// The type index of `list` (`decl::PREDEFINED`).
const PREDEFINED_LIST: u32 = 9;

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

/// Parse `type r = {m: <annotation>}` alone: the arena and the node of
/// the field's annotation (a `Ptyp_poly` when it binds variables).
fn parse_field(annotation: &str) -> (ParseArena, CoreTypeIdx) {
    let text = format!("type r = {{m: {annotation}}}\n");
    let mut parser = Parser::new("Case.res", &text);
    let structure = module::parse_structure(&mut parser);
    let root = match &structure[0].pstr_desc {
        StructureItemDesc::Pstr_type(group) => match &group.1[0].ptype_kind {
            TypeKind::Ptype_record(labels) => labels[0].pld_type,
            other => panic!("not a record: {other:?}"),
        },
        other => panic!("not a type: {other:?}"),
    };
    (parser.into_arena(), root)
}

fn annot<'a>(w: &'a mut World, arena: &'a ParseArena) -> Annot<'a> {
    Annot { c: &mut w.c, scopes: &mut w.scopes, arena, st: &mut w.st }
}

fn translate(w: &mut World, arena: &ParseArena, root: CoreTypeIdx, policy: Policy) -> Result<Ty, Stop> {
    annot(w, arena).transl_type(root, policy)
}

/// The canonical form of a node of the new graph, in the syntax of
/// today's canonical signature: `&n(..)` a node that is not a variable,
/// in the order first met, `@n` its later visits (so a type that names
/// itself prints and ends), `'n` a variable and `!n` a universal
/// variable in one numbering, `:name` after a named one.
fn canon(w: &mut World, root: Ty) -> String {
    fn go(w: &mut World, ty: Ty, out: &mut String, vars: &mut Vec<Ty>, nodes: &mut Vec<Ty>) {
        let ty = w.c.g.repr(ty);
        let node = w.c.g.nodes[ty.0 as usize];
        let univar = node.head & EXTENDED != 0
            && matches!(w.c.extras.descriptors[node.a as usize], ExtraDescriptor::Univar(_));
        if node.tag() == VAR || univar {
            let index = vars.iter().position(|&seen| seen == ty).unwrap_or_else(|| {
                vars.push(ty);
                vars.len() - 1
            });
            let name = if univar {
                let ExtraDescriptor::Univar(name) = w.c.extras.descriptors[node.a as usize] else {
                    unreachable!()
                };
                name
            } else {
                node.a
            };
            let _ = write!(out, "{}{index}", if univar { '!' } else { '\'' });
            if name != NONE {
                let _ = write!(out, ":{}", w.scopes.names.text(Name(name)));
            }
            return;
        }
        if let Some(index) = nodes.iter().position(|&seen| seen == ty) {
            let _ = write!(out, "@{index}");
            return;
        }
        let _ = write!(out, "&{}(", nodes.len());
        nodes.push(ty);
        let arity = node.arity();
        if node.head & EXTENDED != 0 {
            assert_eq!(w.c.extras.descriptors[node.a as usize], ExtraDescriptor::Poly, "a node R5a-2 makes");
            out.push_str("poly[");
            for at in 1..arity {
                if at != 1 {
                    out.push_str(", ");
                }
                let bound = w.c.g.lists[(node.b + at) as usize];
                go(w, bound, out, vars, nodes);
            }
            out.push_str("] ");
            let body = w.c.g.lists[node.b as usize];
            go(w, body, out, vars, nodes);
            out.push(')');
            return;
        }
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
                    go(w, param.ty, out, vars, nodes);
                }
                out.push_str(") => ");
                go(w, Ty(node.a), out, vars, nodes);
            }
            other => panic!("a node R5a-2 does not make: tag {other}"),
        }
        out.push(')');
    }
    let mut out = String::new();
    go(w, root, &mut out, &mut Vec::new(), &mut Vec::new());
    out
}

fn value_line(w: &mut World, root: Ty) -> String {
    format!("value v: {}", canon(w, root))
}

/// R5a-2. Reaches `Annot::transl_type`'s alias arm (R5a-2) and the
/// bodies of R5a-1; no later slice.
///
/// Every annotation of [`ALIASES`] is translated to the type today's
/// checker gives it, read live beside the pinned line. Arms of
/// typetexp.ml:394-428: the name was used (first branch), the name is
/// new (second branch), the proxy named or not, an alias inside an
/// alias, an alias used again as an argument.
#[test]
#[ignore = "R5a-2 build"]
fn aliases_agree_with_todays_checker() {
    for (annotation, line) in ALIASES {
        let mut w = world();
        let (arena, root) = parse(annotation);
        let ty = translate(&mut w, &arena, root, Policy::Extensible).expect(annotation);
        assert_eq!(value_line(&mut w, ty), line, "{annotation}");
        assert!(w.st.frames.is_empty() && w.st.values.is_empty(), "{annotation}");
        assert_eq!(w.c.g.level, 1, "{annotation}");
    }
}

/// R5a-2. Reaches the alias arm of `Annot::transl_type` (R5a-2) and the
/// bodies of R5a-1; no later slice.
///
/// `Alias_type_mismatch` (typetexp.ml:403-406, 413-416) is `Stop::Error`
/// and leaves the two stacks empty. A body that does not unify the
/// alias's variable with the aliased type accepts both.
#[test]
#[ignore = "R5a-2 build"]
fn an_alias_bound_to_two_types_is_an_error() {
    for annotation in ALIAS_CLASHES {
        let mut w = world();
        let (arena, root) = parse(annotation);
        assert_eq!(translate(&mut w, &arena, root, Policy::Extensible), Err(Stop::Error), "{annotation}");
        assert!(w.st.frames.is_empty() && w.st.values.is_empty(), "{annotation}");
    }
}

/// R5a-2. Reaches the alias arm of `Annot::transl_type` (R5a-2), the
/// kernel's `Checker::unify_var`, and the bodies of R5a-1; no later
/// slice.
///
/// The alias's variable is entered in the used variables BEFORE the
/// aliased type is translated (typetexp.ml:409-411), so `'b` inside
/// `array<'b> as 'b` is that variable and `unify_var` refuses the
/// binding: every program of [`SELF_ALIASES_OCAML_REFUSES`] is
/// `Stop::Error`, as OCaml and today's checker answer. A body
/// that enters the variable after the aliased type accepts them all.
///
/// Through an abbreviation `unify_var` goes on (`Tvar _, Tconstr _ when
/// deep_occur t1 t2 -> unify`, ctype.ml:2753, and `unify` expands):
/// `id<'b> as 'b` is a variable named `b` (OCaml prints `'a => int`).
#[test]
#[ignore = "R5a-2 build"]
fn a_self_alias_is_refused_as_in_ocaml() {
    for annotation in SELF_ALIASES_OCAML_REFUSES {
        let mut w = world();
        let (arena, root) = parse(annotation);
        assert_eq!(translate(&mut w, &arena, root, Policy::Extensible), Err(Stop::Error), "{annotation}");
    }
    let mut w = world();
    let (arena, root) = parse("(id<'b> as 'b) => int");
    let ty = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    assert_eq!(canon(&mut w, ty), SELF_ALIAS_IDENTITY);
}

/// R5a-2. Reaches the alias arm of `Annot::transl_type` (R5a-2), the
/// kernel's `Checker::unify_var`, and the bodies of R5a-1; no later
/// slice.
///
/// A phantom abbreviation makes a type that names itself: `ph<'b> as
/// 'b` with `type ph<'a> = int` is accepted by OCaml, which prints
/// `(ph<'a> as 'a) => int` (the occurrence walk retries after expanding
/// the constructor, ctype.ml:1384-1408, and the variable is linked to
/// the unexpanded node). The new checker holds the same graph: the
/// argument of the `ph` node is the node itself. The canonical text
/// ends on it (`@1`), `Checker::generalize` and `Checker::copy` end on
/// it, and the copy is again one node that names itself.
#[test]
#[ignore = "R5a-2 build"]
fn a_phantom_self_alias_is_a_type_that_names_itself() {
    let mut w = world();
    w.c.g.begin_def();
    let (arena, root) = parse("(ph<'b> as 'b) => int");
    let ty = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    assert_eq!(canon(&mut w, ty), SELF_ALIAS_PHANTOM);
    w.c.g.end_def();
    w.c.generalize(ty);
    let copy = w.c.copy(ty);
    assert_ne!(copy, ty);
    assert_eq!(canon(&mut w, copy), SELF_ALIAS_PHANTOM);
}

/// R5a-2. Reaches the alias arm of `Annot::transl_type` (R5a-2) and the
/// bodies of R5a-1; no later slice.
///
/// What the arm leaves, for `(array<'a> as 'b, 'b, 'a)` one level up:
/// the used variables are `b` first (entered when the alias node is
/// entered, at the ALIAS node's location, 410-411), then `a`; the row
/// of the alias node holds the aliased type's node; every node is at
/// the current level; and no node is made for the second use of `'b`.
#[test]
#[ignore = "R5a-2 build"]
fn an_alias_enters_its_variable_first_at_the_alias_location() {
    let mut w = world();
    w.c.g.begin_def();
    let level = w.c.g.level;
    let (arena, root) = parse("(array<'a> as 'b, 'b, 'a)");
    let first = w.c.g.nodes.len();
    let ty = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    let names: Vec<&str> = w.st.vars.used.iter().map(|used| w.scopes.names.text(used.name)).collect();
    assert_eq!(names, ["b", "a"]);
    let crate::parser::ast::CoreTypeDesc::Ptyp_tuple(components) = &arena.get_core_type(root).ptyp_desc else {
        panic!("a tuple");
    };
    let alias = arena.type_list(*components)[0];
    assert!(matches!(arena.get_core_type(alias).ptyp_desc, crate::parser::ast::CoreTypeDesc::Ptyp_alias(_)));
    assert_eq!(w.st.vars.used[0].loc, arena.get_core_type(alias).ptyp_loc.0);
    let tuple = w.c.g.nodes[ty.0 as usize];
    let component = w.c.g.lists[tuple.b as usize];
    let aliased = w.c.g.repr(w.st.rows[alias.0 as usize].ty);
    assert_eq!(aliased, w.c.g.repr(component));
    assert_eq!(w.c.g.nodes[aliased.0 as usize].tag(), CONSTR);
    for node in &w.c.g.nodes[first..] {
        assert!(node.level == level || node.tag() == super::graph::LINK, "{node:?}");
    }
    // The alias's variable, `'a`, `array<'a>` and the tuple: four nodes.
    assert_eq!(w.c.g.nodes.len() - first, 4);
}

/// The translation of a record field's annotation as `transl_label`
/// runs it (`transl_simple_type env closed`, typedecl.ml:195: the fixed
/// policy), with `declared` the names of the declaration's parameters.
fn field_type(w: &mut World, annotation: &str, declared: &[&str]) -> Result<Ty, Stop> {
    let (arena, root) = parse_field(annotation);
    let level = w.c.g.level;
    w.st.vars.reset(level);
    w.c.g.begin_def();
    let mut a = annot(w, &arena);
    for name in declared {
        let name = a.scopes.names.intern(name);
        let serial = a.c.g.nodes.len() as u32;
        let level = a.st.vars.global_level;
        let ty = a.c.g.push(Node { head: VAR, level, a: name.0, b: serial });
        a.add_declared(name, ty, NONE);
    }
    let result = a.transl_simple_type(root, true);
    w.c.g.end_def();
    result
}

/// R5a-2. Reaches the polymorphic arm of `Annot::transl_type`,
/// `Annot::univar`, `Annot::transl_simple_type`, `Annot::globalize`,
/// `Annot::add_declared`, `TypeVars::reset` (all R5a-2) and the bodies
/// of R5a-1; no later slice.
///
/// Every row of [`FIELDS`]: the type today's checker gives the field,
/// read live, or `Stop::Error` where it refuses, except the alias of a
/// universal variable (`'a. ('a as 'b) => 'b`), which both compilers
/// accept and the new checker DECLINES (`Declined::PolyType`, decision
/// 16 of CHECKER_REWRITE 10.12: the used variable `b` is the universal
/// variable when `globalize` meets it and its unification is skipped,
/// typetexp.ml:712-717).
#[test]
#[ignore = "R5a-2 build"]
fn polymorphic_fields_agree_with_todays_checker() {
    for (annotation, line) in FIELDS {
        let mut w = world();
        let result = field_type(&mut w, annotation, &[]);
        assert_eq!(old_line(&field(annotation), LABEL).as_deref(), line, "{annotation}");
        assert!(w.st.vars.univars.is_empty(), "{annotation}");
        assert_eq!(w.c.g.level, 1, "{annotation}");
        if annotation == "'a. ('a as 'b) => 'b" {
            assert_eq!(result, Err(Stop::Declined(Declined::PolyType)));
            assert_eq!(w.c.g.speculation_depth, 0, "the speculation is closed before the decline");
            continue;
        }
        match line {
            Some(line) => assert_eq!(canon(&mut w, result.expect(annotation)), line, "{annotation}"),
            None => assert_eq!(result, Err(Stop::Error), "{annotation}"),
        }
    }
}

/// R5a-2. Reaches the polymorphic arm of `Annot::transl_type`,
/// `Annot::univar` (R5a-2) and the bodies of R5a-1; no later slice.
///
/// What the arm leaves for `'a 'b. 'a => int` at level 1
/// (typetexp.ml:545-571): the level is back; the list of universal
/// variables is empty and the name `a` finds none; the polymorphic node
/// and its body are at the current level, not generic (`unify_var env
/// (newvar ()) ty'`, 570, lowers the generic `Tpoly`); ONE universal
/// variable was made (`Extras::univars`), named `a`, in slot 1 of the
/// node; `'b`, which does not occur, is still a variable.
#[test]
#[ignore = "R5a-2 build"]
fn a_polymorphic_type_binds_the_variables_that_occur() {
    let mut w = world();
    let (arena, root) = parse_field("'a 'b. 'a => int");
    let univars = w.c.extras.univars;
    let ty = translate(&mut w, &arena, root, Policy::Fixed).unwrap();
    assert_eq!(w.c.g.level, 1);
    assert!(w.st.vars.univars.is_empty());
    let a = w.scopes.names.intern("a");
    assert_eq!(annot(&mut w, &arena).univar(a), Ty(NONE));
    assert_eq!(w.c.extras.univars, univars + 1);
    let poly = w.c.g.nodes[ty.0 as usize];
    assert_eq!(poly.head, TUPLE | EXTENDED | 2 << 8);
    assert_eq!(w.c.extras.descriptors[poly.a as usize], ExtraDescriptor::Poly);
    assert_eq!(poly.level, 1);
    let body = w.c.g.lists[poly.b as usize];
    assert_eq!(w.c.g.nodes[body.0 as usize].level, 1);
    let bound = w.c.g.lists[(poly.b + 1) as usize];
    let bound = w.c.g.nodes[bound.0 as usize];
    assert_eq!(bound.head, TUPLE | EXTENDED);
    assert_eq!(bound.level, 1);
    assert_eq!(w.c.extras.descriptors[bound.a as usize], ExtraDescriptor::Univar(a.0));
    // No used variable: the names of a binder are not used variables.
    assert!(w.st.vars.used.is_empty());
}

/// R5a-2. Reaches the polymorphic arm of `Annot::transl_type`,
/// `Annot::univar` (R5a-2) and the bodies of R5a-1; no later slice.
///
/// A universal variable hides a used variable of its name inside its
/// binder only (`univars () := new_univars @ !(univars ())`, 550;
/// `univars () := old_univars`, 553; the lookup of a variable tries
/// the universal ones first, 308). OCaml: `('a, {"m": 'a. 'a => 'a}) =>
/// 'a` prints `('b, {"m": 'a. 'a => 'a}) => 'b`. Here: `'a` is used
/// (one annotation), then the field `'a. 'a => 'a` is translated, then
/// `'a` again: the first and the third are one variable node, and the
/// field's bound variable is another node.
#[test]
#[ignore = "R5a-2 build"]
fn a_universal_variable_hides_a_used_variable_inside_its_binder() {
    let mut w = world();
    let (arena, root) = parse("'a");
    let outer = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    let (field_arena, field_root) = parse_field("'a. 'a => 'a");
    w.st.strs.reset();
    let poly = translate(&mut w, &field_arena, field_root, Policy::Extensible).unwrap();
    w.st.strs.reset();
    let again = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    assert_eq!(w.c.g.repr(outer), w.c.g.repr(again));
    assert_eq!(w.c.g.nodes[outer.0 as usize].tag(), VAR);
    let node = w.c.g.nodes[poly.0 as usize];
    let bound = w.c.g.lists[(node.b + 1) as usize];
    assert_ne!(w.c.g.repr(bound), w.c.g.repr(outer));
    assert_eq!(canon(&mut w, poly), "&0(poly[!0:a] &1((!0:a) => !0:a))");
    assert_eq!(w.st.vars.used.len(), 1);
}

/// R5a-2. Reaches the polymorphic arm of `Annot::transl_type` (R5a-2)
/// and the bodies of R5a-1; no later slice.
///
/// An error inside a binder leaves nothing of the binder (10.11, item
/// 4): the graph's level is what it was (the arm's `begin_def` is taken
/// back), the list of universal variables is empty, the two stacks are
/// empty, and the next annotation of the worker translates: `'a` after
/// it is a used variable, not the dead binder's.
#[test]
#[ignore = "R5a-2 build"]
fn an_error_inside_a_binder_leaves_no_binder() {
    let mut w = world();
    w.c.g.begin_def();
    let level = w.c.g.level;
    let (arena, root) = parse_field("'a. missing<'a>");
    assert_eq!(translate(&mut w, &arena, root, Policy::Extensible), Err(Stop::Error));
    assert_eq!(w.c.g.level, level);
    assert!(w.st.vars.univars.is_empty());
    assert!(w.st.frames.is_empty() && w.st.values.is_empty());
    w.st.strs.reset();
    let (arena, root) = parse("'a");
    let a = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    assert_eq!(w.st.vars.used.len(), 1);
    assert_eq!(w.st.vars.used[0].ty, a);
    assert_eq!(w.c.g.nodes[a.0 as usize].level, level);
}

/// The names of `TypeVars::declared`, in the order entered.
fn declared_names(w: &World) -> Vec<&str> {
    w.st.vars.declared.iter().map(|row| w.scopes.names.text(row.name)).collect()
}

/// R5a-2. Reaches `Annot::globalize`, `Annot::transl_simple_type`,
/// `Annot::declared`, `Annot::add_declared`, `TypeVars::reset` (R5a-2)
/// and the bodies of R5a-1; no later slice.
///
/// `globalize_used_variables` (typetexp.ml:705-734) without the fixed
/// policy, on `('zz, 'b, 'a)` one level up: the used variables are
/// visited in the increasing order of their names' bytes (`Tbl.iter`,
/// decision 8), so `type_variables` gains `a`, `b`, `zz` in that order,
/// not the order written; each has a variable at the global level
/// (`new_global_var`), one node with the annotation's variable (the
/// second unification, 727-733); the used variables are empty
/// afterwards; a second annotation of the item finds `'b` and is one
/// node with the first's.
#[test]
#[ignore = "R5a-2 build"]
fn used_variables_are_globalized_in_the_order_of_their_names() {
    let mut w = world();
    let level = w.c.g.level;
    w.st.vars.reset(level);
    assert_eq!(w.st.vars.global_level, level + 1);
    w.c.g.begin_def();
    let (arena, root) = parse("('zz, 'b, 'a)");
    let ty = annot(&mut w, &arena).transl_simple_type(root, false).unwrap();
    assert_eq!(declared_names(&w), ["a", "b", "zz"]);
    assert!(w.st.vars.used.is_empty());
    assert!(w.st.vars.heads.iter().all(|&head| head == NONE));
    let tuple = w.c.g.nodes[ty.0 as usize];
    for (at, row) in [(2, 0), (1, 1), (0, 2)] {
        let written = w.c.g.lists[(tuple.b + at) as usize];
        let global = w.st.vars.declared[row].ty;
        assert_eq!(w.c.g.repr(written), w.c.g.repr(global));
        let node = w.c.g.repr(written);
        assert_eq!(w.c.g.nodes[node.0 as usize].level, level + 1);
        assert_eq!(w.c.g.nodes[node.0 as usize].tag(), VAR);
    }
    assert_eq!(canon(&mut w, ty), "&0(tuple('0:zz, '1:b, '2:a))");
    w.st.strs.reset();
    let (arena, root) = parse("array<'b>");
    let second = annot(&mut w, &arena).transl_simple_type(root, false).unwrap();
    assert_eq!(declared_names(&w), ["a", "b", "zz"]);
    let array = w.c.g.nodes[second.0 as usize];
    let argument = w.c.g.lists[(array.b + 1) as usize];
    let b = w.st.vars.declared[1].ty;
    assert_eq!(w.c.g.repr(argument), w.c.g.repr(b));
}

/// R5a-2. Reaches `Annot::globalize`, `Annot::transl_simple_type`,
/// `TypeVars::reset` (R5a-2) and the bodies of R5a-1; no later slice.
///
/// The global level is not the current one (`new_global_var`,
/// compiler/ml/ctype.ml:213; `reset_global_level`, 157): with the
/// variables reset at level 1 and the annotation `'x` translated two
/// levels up, at level 3, its variable ends at level 2, lowered by the
/// unification with the new global variable (typetexp.ml:709-713). And
/// `transl_simple_type` empties the used variables first (738): `'q`,
/// used by a translation before it, is not globalized.
#[test]
#[ignore = "R5a-2 build"]
fn globalized_variables_are_at_the_global_level() {
    let mut w = world();
    w.st.vars.reset(1);
    w.c.g.begin_def();
    w.c.g.begin_def();
    let (arena, root) = parse("'q");
    translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    w.st.strs.reset();
    let (arena, root) = parse("'x");
    let x = annot(&mut w, &arena).transl_simple_type(root, false).unwrap();
    let x = w.c.g.repr(x);
    assert_eq!(w.c.g.nodes[x.0 as usize].level, 2);
    assert_eq!(declared_names(&w), ["x"]);
}

/// R5a-2. Reaches `Annot::globalize`, `Annot::transl_simple_type`,
/// `Annot::add_declared`, `TypeVars::reset` (R5a-2) and the bodies of
/// R5a-1; no later slice.
///
/// The fixed policy (721-722): a used variable that is still a variable
/// and is not a declared one is `Unbound_type_variable`, `Stop::Error`
/// (`type t = {x: ('b, 'a)}`, refused by both compilers); with both
/// declared the annotation is the declared variables' own nodes (`type
/// t<'a, 'b> = {x: ('b, 'a)}`); a used variable that is bound to a type
/// by an alias is no error (`fixed && is_Tvar (repr ty)`): `(int as 'c,
/// 'c)` passes under the fixed policy and enters `c`.
#[test]
#[ignore = "R5a-2 build"]
fn the_fixed_policy_refuses_a_variable_that_is_not_declared() {
    let mut w = world();
    assert_eq!(field_type(&mut w, "('b, 'a)", &[]), Err(Stop::Error));
    let mut w = world();
    assert_eq!(field_type(&mut w, "('b, 'a)", &["a"]), Err(Stop::Error));
    let mut w = world();
    let ty = field_type(&mut w, "('b, 'a)", &["a", "b"]).unwrap();
    assert_eq!(canon(&mut w, ty), "&0(tuple('0:b, '1:a))");
    let tuple = w.c.g.nodes[ty.0 as usize];
    let first = w.c.g.lists[tuple.b as usize];
    let b = w.st.vars.declared[1].ty;
    assert_eq!(w.c.g.repr(first), w.c.g.repr(b));
    assert_eq!(declared_names(&w), ["a", "b"]);
    let mut w = world();
    let ty = field_type(&mut w, "(int as 'c, 'c)", &[]).unwrap();
    assert_eq!(canon(&mut w, ty), "&0(tuple(&1(int), @1))");
    assert_eq!(declared_names(&w), ["c"]);
}

/// R5a-2. Reaches `Annot::globalize`, `Annot::transl_simple_type`,
/// `Annot::add_declared`, `TypeVars::reset` (R5a-2) and the bodies of
/// R5a-1; no later slice.
///
/// The second unification (727-733, `Type_mismatch`): the variables of
/// an item outlive one annotation, so a name bound to `int` by one
/// annotation and to `string` by the next is `Stop::Error` at the
/// second, and bound to `int` twice is accepted with one `int` node
/// class (`type t<'a> = {x: int as 'a, y: string as 'a}` is refused by
/// today's checker and `.. y: int as 'a}` accepted:
/// `old_checker_globalize_programs_are_pinned`).
#[test]
#[ignore = "R5a-2 build"]
fn a_name_bound_to_two_types_by_two_annotations_is_an_error() {
    let mut w = world();
    let level = w.c.g.level;
    w.st.vars.reset(level);
    w.c.g.begin_def();
    let (arena, root) = parse("int as 'a");
    let first = annot(&mut w, &arena).transl_simple_type(root, false).unwrap();
    w.st.strs.reset();
    let second = annot(&mut w, &arena).transl_simple_type(root, false).unwrap();
    let a = w.st.vars.declared[0].ty;
    assert_eq!(w.c.g.repr(a), w.c.g.repr(first));
    assert_eq!(w.c.g.repr(a), w.c.g.repr(second));
    w.st.strs.reset();
    let (arena, root) = parse("string as 'a");
    assert_eq!(annot(&mut w, &arena).transl_simple_type(root, false), Err(Stop::Error));
}

/// R5a-2. Reaches `Annot::transl_type_scheme` and everything it calls
/// (`TypeVars::reset`, `Annot::transl_simple_type`, `Annot::globalize`,
/// all R5a-2) and the bodies of R5a-1; no later slice.
///
/// `transl_type_scheme` (typetexp.ml:751-756) on `('a, 'a) => 'b`: the
/// line today's checker prints, read live; the level is what it was;
/// every node of the type is generic; two copies are two types whose
/// variables are their own (OCaml: `f(1, 2)` and `f("a", "b")` both
/// type); the variables of the item before are forgotten (`'a` of an
/// earlier scheme is not this one's). An error gives the level back.
#[test]
#[ignore = "R5a-2 build"]
fn a_scheme_is_generalized() {
    let mut w = world();
    let level = w.c.g.level;
    let (arena, root) = parse("('a, 'a) => 'b");
    let ty = annot(&mut w, &arena).transl_type_scheme(root).unwrap();
    assert_eq!(w.c.g.level, level);
    assert_eq!(value_line(&mut w, ty), "value v: &0(('0:a, '0:a) => '1:b)");
    assert_eq!(
        old_line("external v: ('a, 'a) => 'b = \"v\"\n", "value v: ").as_deref(),
        Some("&0(('0:a, '0:a) => '1:b)")
    );
    let arrow = w.c.g.nodes[ty.0 as usize];
    assert_eq!(arrow.level, GENERIC);
    for at in 0..2 {
        let param = w.c.g.params[(arrow.b + at) as usize].ty;
        let param = w.c.g.repr(param);
        assert_eq!(w.c.g.nodes[param.0 as usize].level, GENERIC);
    }
    let (one, two) = (w.c.copy(ty), w.c.copy(ty));
    let int = constr_at(&mut w.c, level, 0, &[]);
    let string = constr_at(&mut w.c, level, 14, &[]);
    let first = w.c.g.params[w.c.g.nodes[one.0 as usize].b as usize].ty;
    let other = w.c.g.params[w.c.g.nodes[two.0 as usize].b as usize].ty;
    assert!(w.c.unify(first, int).is_ok());
    assert!(w.c.unify(other, string).is_ok());
    // The next item: its `'a` is a new variable.
    w.st.strs.reset();
    let (arena, root) = parse("'a");
    let next = annot(&mut w, &arena).transl_type_scheme(root).unwrap();
    let old = w.c.g.params[arrow.b as usize].ty;
    assert_ne!(w.c.g.repr(next), w.c.g.repr(old));
    assert_eq!(declared_names(&w), ["a"]);
    w.st.strs.reset();
    let (arena, root) = parse("missing");
    assert_eq!(annot(&mut w, &arena).transl_type_scheme(root), Err(Stop::Error));
    assert_eq!(w.c.g.level, level);
}

/// R5a-2. Reaches `TypeVars::reset`, `Annot::add_declared`,
/// `Annot::declared` (R5a-2) and the bodies of R5a-1; no later slice.
///
/// `reset_type_variables` (typetexp.ml:213-216): the declared variables
/// are forgotten head by head (the table by name is never filled
/// whole), the used variables with them, and the global level is one
/// above the level given (`reset_global_level`, ctype.ml:157).
#[test]
#[ignore = "R5a-2 build"]
fn reset_forgets_the_declared_variables() {
    let mut w = world();
    let (arena, root) = parse("('x, 'y)");
    w.st.vars.reset(4);
    assert_eq!(w.st.vars.global_level, 5);
    annot(&mut w, &arena).transl_simple_type(root, false).unwrap();
    assert_eq!(declared_names(&w), ["x", "y"]);
    let x = w.scopes.names.intern("x");
    assert_ne!(annot(&mut w, &arena).declared(x), Ty(NONE));
    w.st.vars.reset(1);
    assert_eq!(w.st.vars.global_level, 2);
    assert!(w.st.vars.declared.is_empty() && w.st.vars.used.is_empty());
    assert!(w.st.vars.declared_heads.iter().all(|&head| head == NONE));
    assert_eq!(annot(&mut w, &arena).declared(x), Ty(NONE));
}

/// R5a-2. Reaches `Annot::unify_params` (R5a-2) and the bodies of
/// R5a-1; no later slice.
///
/// Every row of [`PARAMETERS`]: the type today's checker gives the
/// annotation, read live, or `Stop::Error` where it refuses. Arms of
/// typetexp.ml:372-389 and ctype.ml:2748-2765: a parameter's instance
/// that is a variable is linked to the argument; a second parameter
/// that is the same instance unifies the two arguments; an instance
/// that is not a variable is unified (`cl`).
#[test]
#[ignore = "R5a-2 build"]
fn parameters_without_plain_params_agree_with_todays_checker() {
    for (annotation, line) in PARAMETERS {
        let mut w = world();
        let (arena, root) = parse(annotation);
        let result = translate(&mut w, &arena, root, Policy::Extensible);
        let old = old_line(&external(annotation), "value v: ").map(|line| format!("value v: {line}"));
        assert_eq!(old.as_deref(), line, "{annotation}");
        match line {
            Some(line) => assert_eq!(value_line(&mut w, result.expect(annotation)), line, "{annotation}"),
            None => assert_eq!(result, Err(Stop::Error), "{annotation}"),
        }
        assert!(w.st.frames.is_empty() && w.st.values.is_empty(), "{annotation}");
    }
}

/// R5a-2. Reaches `Annot::unify_params` (R5a-2) and the bodies of
/// R5a-1; no later slice.
///
/// `instance_list` is ONE copy session (ctype.ml:891-894) of generic
/// nodes at the current level: after `sh<'x, 'y>` one level up, the
/// declared parameter of `sh` is still a generic variable bound to
/// nothing (a body that unifies the declared nodes themselves binds
/// them, and the next use of `sh` in the unit fails): `sh<int, int>`
/// then `sh<string, string>` both translate. The argument of a
/// parameter's instance is lowered to the annotation's level
/// (`update_level env t1.level t2`, 2758): `'x`, first used one level
/// deeper, is at the annotation's level afterwards.
#[test]
#[ignore = "R5a-2 build"]
fn the_declared_parameters_are_instantiated_not_bound() {
    let mut w = world();
    let (arena, root) = parse("sh<int, int>");
    translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    w.st.strs.reset();
    let (arena, root) = parse("sh<string, string>");
    translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    let declared = w.st.params[w.st.params_of[w.sh as usize] as usize];
    let node = w.c.g.nodes[declared.0 as usize];
    assert_eq!((node.tag(), node.level), (VAR, GENERIC));
    let outer = w.c.g.level;
    w.c.g.begin_def();
    w.st.strs.reset();
    let (arena, root) = parse("'x");
    let x = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    assert_eq!(w.c.g.nodes[x.0 as usize].level, outer + 1);
    w.c.g.end_def();
    w.st.strs.reset();
    let (arena, root) = parse("sh<'x, 'y>");
    translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    let x = w.c.g.repr(x);
    assert_eq!(w.c.g.nodes[x.0 as usize].level, outer);
}

/// The steps of `run` in a new world on the annotation `make(n)` gives,
/// at 1,000 and at 10,000: linear, and counted at all.
fn linear(shape: &str, make: impl Fn(usize) -> String, run: impl Fn(&mut World, &ParseArena, CoreTypeIdx), per_element: u64) {
    let steps_at = |n: usize| {
        let mut w = world();
        let (arena, root) = parse_field(&make(n));
        steps::scope(|| run(&mut w, &arena, root))
    };
    let (small, large) = (steps_at(1_000), steps_at(10_000));
    assert!(small >= 1_000, "{shape}: {small} steps at 1,000");
    assert!(large <= 11 * small, "{shape}: {small} at 1,000, {large} at 10,000");
    assert!(
        large <= per_element * 10_000 + 100,
        "{shape}: {large} steps at 10,000, more than {per_element} an element"
    );
}

fn extensible(w: &mut World, arena: &ParseArena, root: CoreTypeIdx) {
    translate(w, arena, root, Policy::Extensible).expect("the annotation translates");
}

/// R5a-2. Reaches the alias arm of `Annot::transl_type` (R5a-2) and the
/// bodies of R5a-1; no later slice.
///
/// The loop over frames with alias nodes: n aliases of n names in one
/// tuple, `(int as 'v0, int as 'v1, ..)`. An alias is entered once (1
/// step) around a constructor without arguments (4 steps); `unify_var`
/// of a new variable with a node without a child walks nothing, and
/// reading the variable back follows its link (measured on the
/// prototype: 70,001 at 10,000).
#[test]
#[ignore = "R5a-2 build"]
fn ten_thousand_aliases() {
    let make = |n: usize| format!("({})", (0..n).map(|i| format!("int as 'v{i}")).collect::<Vec<_>>().join(", "));
    linear("aliases", make, extensible, 7);
}

/// R5a-2. Same bodies as `ten_thousand_aliases`.
///
/// n uses of ONE alias after it: `(k<int> as 'a, 'a, 'a, ..)` is one
/// load and one link followed a use (the alias's variable is a link to
/// the aliased type; measured on the prototype: 20,015 at 10,000) and
/// no node, where a body that takes an instance or unifies at every
/// use pays the aliased type each time.
#[test]
#[ignore = "R5a-2 build"]
fn ten_thousand_uses_of_one_alias() {
    let make = |n: usize| format!("(k<int> as 'a, {})", vec!["'a"; n].join(", "));
    linear("uses of an alias", make, extensible, 2);
    let mut w = world();
    let (arena, root) = parse_field(&make(10_000));
    let first = w.c.g.nodes.len();
    let ty = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    // The alias's variable, `int`, `k<int>` and the tuple.
    assert_eq!(w.c.g.nodes.len() - first, 4);
    let tuple = w.c.g.nodes[ty.0 as usize];
    assert_eq!(tuple.arity(), 10_001);
    let k = w.c.g.lists[tuple.b as usize];
    let k = w.c.g.repr(k);
    for at in 0..tuple.arity() {
        let slot = w.c.g.lists[(tuple.b + at) as usize];
        assert_eq!(w.c.g.repr(slot), k);
    }
}

/// R5a-2. Same bodies as `ten_thousand_aliases`.
///
/// Aliases nested n deep around one type: `((int as 'v0) as 'v1) ..`.
/// Each alias's `unify_var` meets the node of the one inside (a
/// constructor without a child): no walk; 4 steps an alias (measured
/// on the prototype: 40,003 at 10,000: the node entered and the links
/// followed to the node inside). The parse runs on a thread with a large stack (the
/// parser recurses; the translation does not).
#[test]
#[ignore = "R5a-2 build"]
fn aliases_nested_ten_thousand_deep() {
    let steps_at = |n: usize| {
        let mut annotation = String::from("int");
        for i in 0..n {
            annotation = format!("({annotation} as 'v{i})");
        }
        let (arena, root) = std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn(move || parse_field(&annotation))
            .unwrap()
            .join()
            .unwrap();
        std::thread::Builder::new()
            .stack_size(2 << 20)
            .spawn(move || {
                let mut w = world();
                steps::scope(|| extensible(&mut w, &arena, root))
            })
            .unwrap()
            .join()
            .unwrap()
    };
    let (small, large) = (steps_at(1_000), steps_at(10_000));
    assert!(small >= 1_000, "{small} steps at 1,000");
    assert!(large <= 11 * small, "{small} at 1,000, {large} at 10,000");
    assert!(large <= 4 * 10_000 + 100, "{large} steps at 10,000");
}

/// R5a-2. Reaches `Annot::globalize`, `Annot::transl_simple_type`,
/// `TypeVars::reset` (R5a-2) and the bodies of R5a-1; no later slice.
///
/// The two loops of `globalize` over the used variables, and the loop
/// of `TypeVars::reset` over the declared ones: n distinct variables in
/// one tuple, written in DECREASING order of their names so that the
/// sort has work. Per variable: 1 step entered, 1 forgotten, 1 in each
/// loop of `globalize`, and the two unifications of two variables. The
/// comparisons of the sort are not steps; the structure is read: the
/// declared names come out increasing. Measured on the prototype:
/// 60,001 at 10,000.
#[test]
#[ignore = "R5a-2 build"]
fn ten_thousand_variables_globalized() {
    let make = |n: usize| format!("({})", (0..n).rev().map(|i| format!("'v{i:05}")).collect::<Vec<_>>().join(", "));
    let run = |w: &mut World, arena: &ParseArena, root: CoreTypeIdx| {
        w.st.vars.reset(1);
        w.c.g.begin_def();
        annot(w, arena).transl_simple_type(root, false).expect("the annotation translates");
        w.c.g.end_def();
    };
    linear("globalized variables", make, run, 6);
    let mut w = world();
    let (arena, root) = parse_field(&make(10_000));
    run(&mut w, &arena, root);
    let names = declared_names(&w);
    assert_eq!(names.len(), 10_000);
    assert!(names.windows(2).all(|pair| pair[0].as_bytes() < pair[1].as_bytes()));
    let steps = steps::scope(|| w.st.vars.reset(1));
    assert!((10_000..=10_100).contains(&steps), "{steps} steps to forget 10,000 declared variables");
}

/// R5a-2. Reaches the polymorphic arm of `Annot::transl_type`,
/// `Annot::univar` (R5a-2) and the bodies of R5a-1; no later slice.
///
/// The loops of the polymorphic arm: over the variables of the binder
/// when it is entered, over the body for `deep_occur` (ONE walk for the
/// whole list), and over the list again to bind. `'v0 .. 'v<n-1>.
/// ('v0, .., 'v<n-1>)`: per variable 1 step in each loop, 1 for its use
/// and 1 for its node in `generalize` and in the last lowering. A body
/// that walks the type once per variable of the list (`deep_occur v
/// ty` as written, typetexp.ml:560) is quadratic and fails here.
/// Measured on the prototype: 70,006 at 10,000.
#[test]
#[ignore = "R5a-2 build"]
fn ten_thousand_universal_variables() {
    let make = |n: usize| {
        let names: Vec<String> = (0..n).map(|i| format!("'v{i}")).collect();
        format!("{}. ({})", names.join(" "), names.join(", "))
    };
    linear("universal variables", make, extensible, 7);
    let mut w = world();
    let (arena, root) = parse_field(&make(10_000));
    let before = w.c.extras.univars;
    let ty = translate(&mut w, &arena, root, Policy::Extensible).unwrap();
    assert_eq!(w.c.extras.univars - before, 10_000);
    assert_eq!(w.c.g.nodes[ty.0 as usize].arity(), 10_001);
    assert!(w.st.vars.univar_heads.iter().all(|&head| head == NONE));
}

/// R5a-2. Reaches `Annot::unify_params` (R5a-2) and the bodies of
/// R5a-1; no later slice.
///
/// The loops of `unify_params` over the parameters: a type of n
/// parameters that are all ONE variable, applied to n times `int`. Per
/// parameter: the 4 steps of `int`, 1 in each of the two loops
/// (`unify_param`, then `enforce_constraints`), and the unification of
/// two `int` nodes after the first (measured on the prototype: 139,995
/// at 10,000).
#[test]
#[ignore = "R5a-2 build"]
fn ten_thousand_shared_parameters() {
    let steps_at = |n: usize| {
        let mut w = world();
        let wide = declare(&mut w, "wide", n as u16, 0);
        let shared = var_at(&mut w.c, GENERIC);
        parameters(&mut w, wide, &vec![shared; n]);
        let (arena, root) = parse(&format!("wide<{}>", vec!["int"; n].join(", ")));
        steps::scope(|| extensible(&mut w, &arena, root))
    };
    let (small, large) = (steps_at(1_000), steps_at(10_000));
    assert!(small >= 1_000, "{small} steps at 1,000");
    assert!(large <= 11 * small, "{small} at 1,000, {large} at 10,000");
    assert!(large <= 14 * 10_000 + 100, "{large} steps at 10,000");
}

/// Every ignored test of this file names its slice as `R5a-<n> build`,
/// and its doc comment names no slice after its own (the check of
/// `r5a_tests::ignored_tests_name_the_slices_they_reach`, on this
/// file). The number of ignored tests is not pinned.
#[test]
fn ignored_tests_name_the_slices_they_reach() {
    let lines: Vec<&str> = include_str!("r5a2_tests.rs").lines().collect();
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
