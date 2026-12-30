//! Tests of the inclusion in a published signature (R6f, CHECKER_REWRITE.md
//! 10.27). The wanted signature is that of the unit `Want`, written as an
//! implementation.

use super::decl_oracle::{Library, NewSide, parsed, unit_of};
use super::expand::ExpandMode;
use super::graph::NONE;
use super::include::{How, Included, Includes, Mismatch, Tables, Wanted};
use super::module::Structure;
use super::name_table::Name;
use super::scope::{BinderKind, POSITIVE, Resolved, ResolvedKind, Scopes, USED};
use super::unit::Unit;
use super::walk::ErrorKind;
use super::{Stop, steps};

fn side_of(want: &str) -> NewSide {
    Library::new(&[("Want", want)]).worker()
}

fn text(scopes: &Scopes, key: u32) -> String {
    scopes.names.text(Name(key >> 3)).to_string()
}

/// What the inclusion of `have` in `Want` answers, and what `read` makes of it,
/// while the worker still holds the unit; then the worker is reset, and no entry of
/// another unit's types is left.
fn included<T>(
    side: &mut NewSide,
    have: &str,
    read: impl FnOnce(&NewSide, &Includes) -> T,
) -> (Result<(), Stop>, T) {
    let (arena, structure) = parsed(have);
    let unit = unit_of(&arena, &structure);
    side.worker
        .walk(&unit, &mut side.units)
        .expect("the unit alone is accepted");
    let name = side.worker.scopes.names.intern("Want");
    let known = side.worker.scopes.unit_by_name(name, &mut side.units);
    let unit_index = known.expect("published");
    let signature = side.worker.scopes.units[unit_index as usize]
        .segment
        .signature
        .unit
        .expect("a unit")
        .signature;
    let mut includes = Includes::default();
    let worker = &mut side.worker;
    worker.tell_deprecated_lets();
    // `walk` ended the unit as one without an interface, which exports all it has.
    let binders = &mut worker.scopes.binders;
    for at in worker.scopes.frozen.binders as usize..binders.used.len() {
        binders.used[at] &= !(USED | POSITIVE);
    }
    let whole = Structure {
        log: worker.scopes.frozen.log,
        first: worker.scopes.frozen.binders,
    };
    let types = worker.c.types.rows.clone();
    // Expansions that the walk may leave behind.
    for at in whole.first as usize..worker.scopes.binders.used.len() {
        if worker.scopes.binders.kind[at] == BinderKind::Let {
            let scheme = worker.scopes.binders.payload[at];
            let ty = worker.w.schemes[scheme as usize].ty;
            let _expanded = worker.c.expand_head(ty, ExpandMode::Safe);
        }
    }
    let mut tables = Tables {
        c: &mut worker.c,
        scopes: &mut worker.scopes,
        decls: &mut worker.decls,
        st: &mut worker.st,
        w: &worker.w,
        units: &mut side.units,
        arena: &arena,
        items: unit.items,
    };
    let want = Wanted {
        unit: unit_index,
        signature,
    };
    let answer = includes.include(&mut tables, whole, want);
    // What is abstract meanwhile is what it was.
    assert_eq!(side.worker.c.types.rows[..types.len()], types, "{have}");
    let read = read(side, &includes);
    side.worker.reset();
    assert_eq!(side.worker.st.foreign.live(), 0, "{have}");
    (answer, read)
}

/// `rows` of a coercion, those of a module that changes in braces.
fn coercion(includes: &Includes, rows: &[Included], name: &dyn Fn(u32) -> String) -> String {
    let rows = rows.iter().map(|row| {
        let external = matches!(row.how, How::External(_));
        assert_eq!(external, row.position == NONE);
        let name_of = name(row.have.0);
        match row.how {
            How::External(_) => format!("{name_of}!"),
            How::AsIs => format!("{name_of}@{}", row.position),
            How::Alias(NONE) => format!("{name_of}@{}=", row.position),
            How::Module(at) | How::Alias(at) => {
                let run = includes.modules[at as usize];
                let inner = &includes.inner[run.start as usize..][..run.len as usize];
                let inner = coercion(includes, inner, name);
                let alias = if let How::Alias(_) = row.how { "=" } else { "" };
                format!("{name_of}@{}{alias}{{{inner}}}", row.position)
            }
        }
    });
    rows.collect::<Vec<_>>().join(" ")
}

/// The coercion as `name@position`, `!` after an external that becomes a value; or
/// the mismatch as `missing n` or `differs name`.
fn shown(side: &mut NewSide, have: &str) -> String {
    let (answer, shown) = included(side, have, |side, includes| {
        let scopes = &side.worker.scopes;
        let name = |item: u32| {
            let key = match Resolved(item).kind() {
                ResolvedKind::Import(row) => scopes.imported_members[row as usize].key,
                _ => scopes.binders.key[item as usize],
            };
            text(scopes, key)
        };
        match includes.mismatch {
            Some(Mismatch::Missing { count, .. }) => format!("missing {count}"),
            Some(
                Mismatch::Value { have, .. }
                | Mismatch::Exception { have, .. }
                | Mismatch::Module { have, .. }
                | Mismatch::ModuleType { have, .. },
            ) => {
                format!("differs {}", name(have.0))
            }
            Some(Mismatch::Type { .. }) => {
                let all = includes.declarations.differences.iter();
                all.map(|one| format!("{one:?}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            }
            None => {
                let rows = coercion(includes, &includes.rows, &name);
                match includes.identity {
                    true => format!("= {rows}"),
                    false => rows,
                }
            }
        }
    });
    match answer {
        Ok(()) => shown,
        Err(Stop::Error) => shown,
        Err(stop) => format!("{stop:?}"),
    }
}

/// Each answer is OCaml's, as an interface and an implementation.
#[test]
fn values_are_included_as_ocaml_includes_them() {
    let cases = [
        (
            "let b = 1\nlet a = 1",
            "let a = 1\nlet hidden = 3\nlet b = 2\nlet a = 4",
            "b@2 a@3",
        ),
        (
            "let a = 1\nlet b = \"\"",
            "let a = 1\nlet b = \"\"",
            "= a@0 b@1",
        ),
        // One more at the end: in place, and not all of it.
        ("let a = 1", "let a = 1\nlet b = \"\"", "a@0"),
        ("let x = \"\"", "let x = 1\nlet x = \"\"", "x@1"),
        ("let x = 1", "let x = 1\nlet x = \"\"", "differs x"),
        ("let id = (x: int) => x", "let id = x => x", "= id@0"),
        ("let id = x => x", "let id = (x: int) => x", "differs id"),
        (
            "let f = (x: int, y: int) => x",
            "let f = (x: int) => (y: int) => x",
            "differs f",
        ),
        (
            "let f = (~x: int) => x",
            "let f = (x: int) => x",
            "differs f",
        ),
        // All that is missing, before anything is compared.
        (
            "let y = 1\nlet x = 1\nlet z = 1",
            "let x = \"\"",
            "missing 2",
        ),
        // The first that differs in the order of the wanted signature.
        (
            "let b = 1\nlet a = 1",
            "let a = \"\"\nlet b = \"\"",
            "differs b",
        ),
        (
            "let g = 1\nlet f = (x: int) => x",
            "external f: 'a => 'a = \"%identity\"\nlet g = 1",
            "g@0 f!",
        ),
        (
            "external f: int => int = \"%identity\"",
            "let f = (x: int) => x",
            "differs f",
        ),
        // Two externals: neither has a place.
        (
            "external f: int => int = \"%identity\"\nlet x = 1",
            "external g: int => int = \"%negint\"\nlet x = 1\nexternal f: 'a => 'a = \"%identity\"",
            "= x@0",
        ),
        // The order of the names of a pattern (typedtree.ml:497-529).
        (
            "let r1 = 1\nlet w = (1, 2)\nlet y = 1",
            "type r = {r: int, s: int}\nlet {s: r2, r: r1} = {r: 1, s: 2}\nlet (y, z) as w = (1, 2)",
            "r1@0 w@4 y@2",
        ),
        // `%%private` has no place and is missing.
        ("let x = 1", "%%private(let y = 1)\nlet x = y", "= x@0"),
        ("let y = 1", "%%private(let y = 1)\nlet x = y", "missing 1"),
    ];
    let mut wrong = Vec::new();
    for (want, have, expected) in cases {
        let got = shown(&mut side_of(want), have);
        if got != expected {
            wrong.push(format!(
                "{want}\n / {have}\n  expected {expected}, got {got}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A wanted signature, a structure, and how they differ: OCaml's answer for the two as
/// an interface and an implementation. Empty: accepted.
pub(super) const TYPES: &[(&str, &str, &str)] = &[
    ("type t", "type t = int", ""),
    ("type t = int", "type t", "Manifest"),
    ("type t = int", "type t = int", ""),
    ("type t = int", "type u = int\ntype t = u", ""),
    ("type t = string", "type t = int", "Manifest"),
    ("type u\ntype t = u", "type u = int\ntype t = int", ""),
    (
        "type u\ntype t = u",
        "type u = int\ntype t = string",
        "Manifest",
    ),
    ("type t<'a>", "type t<'a> = int", ""),
    ("type t<'a>", "type t", "Arity"),
    ("type t", "type t<'a>", "Arity"),
    ("type t<'a, 'b> = ('a, 'b)", "type t<'b, 'a> = ('b, 'a)", ""),
    (
        "type t<'a, 'b> = ('a, 'b)",
        "type t<'b, 'a> = ('a, 'b)",
        "Manifest",
    ),
    ("type t = private int", "type t = int", ""),
    ("type t = private int", "type v = int\ntype t = v", ""),
    ("type t = private int", "type t = string", "Manifest"),
    ("type t = private A | B", "type t = A | B", ""),
    ("type t", "type t = A | B", ""),
    ("type t", "type t = {a: int}", ""),
    ("type t = A | B", "type t = A | B", ""),
    ("type t = A | B", "type t = B | A", "Order"),
    ("type t = A | B", "type t = A", "OnlyWanted { want: 1 }"),
    ("type t = A", "type t = A | B", "OnlyHave { have: 1 }"),
    (
        "type t = A | B | C",
        "type t = A | X | C",
        "Renamed { have: 1, want: 1 }",
    ),
    (
        "type t = A | B | C | D",
        "type t = B | X | A | D | E",
        "Renamed { have: 1, want: 2 } OnlyHave { have: 4 } Order",
    ),
    (
        "type t = A(int)",
        "type t = A",
        "ConstructorArity { have: 0 }",
    ),
    (
        "type t = A(int)",
        "type t = A(string)",
        "MemberType { have: 0 }",
    ),
    (
        "type t = A(int, int)",
        "type t = A((int, int))",
        "ConstructorArity { have: 0 }",
    ),
    (
        "type t = A({x: int})",
        "type t = A(int)",
        "MemberType { have: 0 }",
    ),
    (
        "type rec t<'a> = A(int): t<int>",
        "type t<'a> = A(int)",
        "MemberType { have: 0 }",
    ),
    (
        "type t = {a: int, b: string}",
        "type t = {a: int, b: string}",
        "",
    ),
    (
        "type t = {a: int, b: string}",
        "type t = {b: string, a: int}",
        "Order",
    ),
    (
        "type t = {a: int, b: string}",
        "type t = {a: string, b: int}",
        "MemberType { have: 0 } MemberType { have: 1 }",
    ),
    (
        "type t = {a: int, b: string}",
        "type t = {a: int}",
        "OnlyWanted { want: 1 }",
    ),
    (
        "type t = {mutable a: int}",
        "type t = {a: int}",
        "Mutable { have: 0 }",
    ),
    (
        "type t = {a: int}",
        "type t = {mutable a: int}",
        "Mutable { have: 0 }",
    ),
    (
        "type t = {a?: int}",
        "type t = {a: option<int>}",
        "Optional { have: 0 }",
    ),
    (
        "type t = {a?: int}",
        "type t = {a: int}",
        "Optional { have: 0 }",
    ),
    (
        "type t = {@as(\"b\") a: int}",
        "type t = {a: int}",
        "RuntimeName { have: 0 }",
    ),
    (
        "type t = {a: int}",
        "type t = {c: int}",
        "Renamed { have: 0, want: 0 }",
    ),
    (
        "type t = {a: int, x: int, b: int}",
        "type t = {a: string, y: int, b: string}",
        "MemberType { have: 0 } Renamed { have: 1, want: 1 } MemberType { have: 2 }",
    ),
    ("type t = {a: int}", "type t = A", "Kind"),
    ("type t = A", "type t = {a: int}", "Kind"),
    ("type t = ..", "type t = A", "Kind"),
    ("type t = A", "type t = int", "Kind"),
    ("type t = {a: int}", "type t", "Kind"),
    (
        "type t = @as(\"x\") A | B",
        "type t = A | B",
        "ConstructorTag { have: 0 }",
    ),
    ("type t = @as(\"A\") A | B", "type t = A | B", ""),
    (
        "type t = @as(\"x\") A(int) | B",
        "type t = A(int) | B",
        "ConstructorTag { have: 0 }",
    ),
    (
        "@tag(\"k\") type t = A(int) | B",
        "type t = A(int) | B",
        "TagName",
    ),
    ("@unboxed type t = A(int)", "type t = A(int)", "Unboxed"),
    ("@unboxed type t = {a: int}", "type t = {a: int}", "Unboxed"),
    ("type t<+'a>", "type t<'a> = 'a", ""),
    ("type t<+'a>", "type t<'a> = 'a => int", "Variance"),
    ("type t<-'a>", "type t<'a> = 'a => int", ""),
    ("type t<'a>", "type t<'a> = 'a", ""),
    ("type t<+'a>", "type t<'a> = {mutable a: 'a}", "Variance"),
    ("type t<+'a> = private A('a)", "type t<'a> = A('a)", ""),
    (
        "type t<'a> = private ('a => int)",
        "type t<'a> = 'a => int",
        "",
    ),
    ("type t<+'a> = private int", "type t<'a> = int", ""),
    ("@immediate type t", "type t = int", ""),
    ("@immediate type t", "type t = string", "Immediate"),
    ("@immediate type t", "type t = A | B", ""),
    (
        "type rec t<'a> = Leaf | Node(t<'a>, 'a)",
        "type rec t<'a> = Leaf | Node(t<'a>, 'a)",
        "",
    ),
    (
        "type rec t<'a> = Leaf | Node(t<'a>, 'a)",
        "type rec t<'a> = Leaf | Node(t<int>, 'a)",
        "MemberType { have: 1 }",
    ),
    (
        "type rec a = A(b)\nand b = B(a)",
        "type rec b = B(a)\nand a = A(b)",
        "",
    ),
    (
        "type rec a = A(b)\nand b",
        "type rec a = A(b)\nand b = B(a)",
        "",
    ),
    (
        "type t<'a, 'b> = A('a, 'b)",
        "type t<'a, 'b> = A('b, 'a)",
        "MemberType { have: 0 }",
    ),
    (
        "type t<'a, 'b> = A('a) | B('b)",
        "type t<'b, 'a> = A('b) | B('a)",
        "",
    ),
    (
        "type t<'a> constraint 'a = int",
        "type t<'a> = int",
        "Constraint",
    ),
    (
        "type t<'a> constraint 'a = int",
        "type t<'a> constraint 'a = int",
        "",
    ),
    (
        "type u = int\ntype t = A(u)",
        "type u = int\ntype t = A(int)",
        "",
    ),
    ("type u\ntype t = A(u)", "type u = int\ntype t = A(int)", ""),
    (
        "type u\ntype t = A(u)",
        "type u = int\ntype t = A(string)",
        "MemberType { have: 0 }",
    ),
    // Private rows (compiler/ml/includecore.ml:88-155).
    ("type t = private [> #a]", "type t = [#a | #b]", ""),
    ("type t = private [> #a]", "type t = [#b]", "Manifest"),
    ("type t = private [> #a]", "type t = [#a]", ""),
    ("type t = private [> #a]", "type t = private [> #a]", ""),
    (
        "type t = private [> #a]",
        "type t = private [> #a | #b]",
        "",
    ),
    (
        "type t = private [> #a | #b]",
        "type t = private [> #a]",
        "Manifest",
    ),
    ("type t = private [< #a | #b]", "type t = [#a]", ""),
    ("type t = private [< #a | #b]", "type t = [#c]", "Manifest"),
    (
        "type t = private [< #a | #b]",
        "type t = [#a | #b | #c]",
        "Manifest",
    ),
    ("type t = private [< #a | #b > #a]", "type t = [#a]", ""),
    (
        "type t = private [< #a | #b > #a]",
        "type t = [#b]",
        "Manifest",
    ),
    (
        "type t = private [> #a(int)]",
        "type t = [#a(int) | #b]",
        "",
    ),
    (
        "type t = private [> #a(int)]",
        "type t = [#a(string)]",
        "Manifest",
    ),
    ("type t = private [> #a(int)]", "type t = [#a]", "Manifest"),
    (
        "type t<'x> = private [> #a('x)]",
        "type t<'y> = [#a('y) | #b]",
        "",
    ),
    (
        "type t<'x, 'y> = private [> #a('x)]",
        "type t<'y, 'x> = [#a('x)]",
        "Manifest",
    ),
    (
        "type t = private {..\"a\": int}",
        "type t = {\"a\": int, \"b\": string}",
        "",
    ),
    (
        "type t = private {..\"a\": int}",
        "type t = {\"b\": string}",
        "Manifest",
    ),
    (
        "type t = private {..\"a\": int}",
        "type t = {\"a\": string}",
        "Manifest",
    ),
    (
        "type t = private {..\"a\": int}",
        "type t = private {..\"a\": int, \"c\": int}",
        "",
    ),
    ("type t = private {..}", "type t = {\"a\": int}", ""),
    (
        "type t = private {..@set \"a\": int}",
        "type t = {\"a\": int}",
        "Manifest",
    ),
    (
        "type t = private {..\"a\": int}",
        "type t = {@set \"a\": int}",
        "",
    ),
    (
        "type t = private {..@set \"a\": int}",
        "type t = {@set \"a\": int}",
        "",
    ),
    ("type t", "type t = private [> #a]", ""),
    ("type t = [#a]", "type t = private [> #a]", "Privacy"),
    (
        "type t = private [#a]",
        "type t = private [> #a]",
        "Manifest",
    ),
    ("type t = private [#a | #b]", "type t = [#a | #b]", ""),
    (
        "type t = private [> #a]",
        "type u = [#a | #b]\ntype t = u",
        "",
    ),
    ("type t = private [> #a]", "type t = int", "Manifest"),
    ("type t = private [> #a]", "type t", "Manifest"),
    (
        "type t = private [> #a]\ntype u = t",
        "type t = [#a]\ntype u = t",
        "",
    ),
    (
        "type t = private [> #a]\ntype u = t",
        "type t = [#a]\ntype u = [#a]",
        "",
    ),
    (
        "type t = private [> #a]\ntype u = A(t)",
        "type t = [#a | #b]\ntype u = A([#a | #b])",
        "",
    ),
    (
        "type rec t = private [> #a(t)]",
        "type rec t = [#a(t) | #b]",
        "",
    ),
    ("type t = private [> #a]", "type t<'a> = [#a]", "Arity"),
    (
        "type t = private [< #a(int) | #b]",
        "type t = [#a(int)]",
        "",
    ),
    (
        "type t = private [< #a(int) | #b]",
        "type t = private [< #a(int) | #b]",
        "",
    ),
    (
        "type t = private [< #a(int) | #b]",
        "type t = private [< #a(int)]",
        "",
    ),
    (
        "type t = private [> #a]\ntype v = private [> #a]",
        "type t = private [> #a]\ntype v = t",
        "",
    ),
    (
        "type t = private [> #a]\ntype v = t",
        "type t = private [> #a]\ntype v = private [> #a]",
        "Privacy",
    ),
    // Constructors that state their result (compiler/ml/includecore.ml:427-437).
    (
        "type rec t<_> = I(int): t<int> | B(bool): t<bool>",
        "type rec t<_> = I(int): t<int> | B(bool): t<bool>",
        "",
    ),
    (
        "type rec t<_> = I(int): t<int> | B(bool): t<bool>",
        "type rec t<_> = I(int): t<int> | B(bool): t<int>",
        "MemberType { have: 1 }",
    ),
    (
        "type rec t<_> = V('a): t<'a>",
        "type rec t<_> = V('b): t<'b>",
        "",
    ),
    (
        "type rec t<_> = E('a, 'b): t<'a>",
        "type rec t<_> = E('b, 'a): t<'b>",
        "",
    ),
    (
        "type rec t<_> = E('a, 'b): t<'a>",
        "type rec t<_> = E('b, 'a): t<'a>",
        "MemberType { have: 0 }",
    ),
    (
        "type rec t<_> = E('a, 'b): t<int>",
        "type rec t<_> = E('a, 'a): t<int>",
        "MemberType { have: 0 }",
    ),
    (
        "type rec t<_> = E('a, 'a): t<int>",
        "type rec t<_> = E('a, 'b): t<int>",
        "MemberType { have: 0 }",
    ),
    (
        "type rec t<_> = I(int): t<int>",
        "type rec t<_> = I(string): t<int>",
        "MemberType { have: 0 }",
    ),
    (
        "type rec t<_> = I(int): t<int>",
        "type rec t<_> = I(int, int): t<int>",
        "ConstructorArity { have: 0 }",
    ),
    (
        "type rec t<_> = I(int): t<int>",
        "type rec t<_> = I: t<int>",
        "ConstructorArity { have: 0 }",
    ),
    (
        "type rec t<_> = I(int, int): t<int>",
        "type rec t<_> = I(int): t<bool>",
        "MemberType { have: 0 }",
    ),
    (
        "type rec t = A: t | B",
        "type rec t = A | B",
        "MemberType { have: 0 }",
    ),
    (
        "type rec t = A | B",
        "type rec t = A: t | B",
        "MemberType { have: 0 }",
    ),
    ("type rec t = A: t | B", "type rec t = A: t | B", ""),
    (
        "type rec t<'a> = V('a)",
        "type rec t<'a> = V('a): t<'a>",
        "MemberType { have: 0 }",
    ),
    (
        "type rec t<_> = I: t<int> | J: t<bool>",
        "type rec t<_> = J: t<bool> | I: t<int>",
        "Order",
    ),
    (
        "type rec t<_> = I: t<int>",
        "type rec t<_> = I: t<int> | J: t<bool>",
        "OnlyHave { have: 1 }",
    ),
    ("type t<_>", "type rec t<_> = I: t<int>", ""),
    ("type t<+'a>", "type rec t<_> = I: t<int>", "Variance"),
    (
        "type rec t<_> = private I: t<int>",
        "type rec t<_> = I: t<int>",
        "",
    ),
    (
        "type rec t<_> = I: t<int>",
        "type i = int\ntype rec t<_> = I: t<i>",
        "",
    ),
    (
        "type rec t<'a, 'b> = P('a): t<'a, int> | Q('b): t<'b, 'b> | N('a)",
        "type rec t<'a, 'b> = P('c): t<'c, int> | Q('a): t<'a, 'a> | N('a)",
        "",
    ),
    (
        "type rec t<'a, 'b> = P('a): t<'a, int> | N('a)",
        "type rec t<'a, 'b> = P('c): t<'c, int> | N('b)",
        "MemberType { have: 1 }",
    ),
    (
        "type rec t<_> = I({x: int}): t<int>",
        "type rec t<_> = I(int): t<int>",
        "MemberType { have: 0 }",
    ),
    (
        "type t = I({x: int, mutable y: string})",
        "type t = I({x: int, mutable y: string})",
        "",
    ),
    (
        "type t = I({x: int})",
        "type t = I({x: string})",
        "ConstructorRecord { have: 0, len: 1 } MemberType { have: 0 }",
    ),
    (
        "type t = I({x: int, y: int})",
        "type t = I({y: int, x: int})",
        "ConstructorRecord { have: 0, len: 1 } Order",
    ),
    (
        "type t = I({x: int, y: int})",
        "type t = I({mutable x: int, y: string})",
        "ConstructorRecord { have: 0, len: 2 } Mutable { have: 0 } MemberType { have: 1 }",
    ),
    (
        "type t = I({x: option<int>})",
        "type t = I({x?: int})",
        "ConstructorRecord { have: 0, len: 1 } Optional { have: 0 }",
    ),
    (
        "type t = I({x: int})",
        "type t = I({@as(\"k\") x: int})",
        "ConstructorRecord { have: 0, len: 1 } RuntimeName { have: 0 }",
    ),
    (
        "type t = I({x: int, y: int})",
        "type t = I({x: int})",
        "ConstructorRecord { have: 0, len: 1 } OnlyWanted { want: 1 }",
    ),
    (
        "type t = I({x: int})",
        "type t = I({x: int, y: int})",
        "ConstructorRecord { have: 0, len: 1 } OnlyHave { have: 1 }",
    ),
    (
        "type t = I({x: int, y: int})",
        "type t = I({z: int, y: int})",
        "ConstructorRecord { have: 0, len: 1 } Renamed { have: 0, want: 0 }",
    ),
    (
        "type t = A(int) | I({x: int}) | J({y: int})",
        "type t = A(string) | I({x: int}) | J({y: string})",
        "MemberType { have: 0 } ConstructorRecord { have: 2, len: 1 } MemberType { have: 0 }",
    ),
    (
        "type t<'a, 'b> = I({x: 'a, y: 'b})",
        "type t<'p, 'q> = I({x: 'p, y: 'q})",
        "",
    ),
    (
        "type t<'a, 'b> = I({x: 'a, y: 'b})",
        "type t<'p, 'q> = I({x: 'q, y: 'p})",
        "ConstructorRecord { have: 0, len: 2 } MemberType { have: 0 } MemberType { have: 1 }",
    ),
    (
        "type t = I({x: int}) | B",
        "type a = I({x: int})\ntype t = | ...a | B",
        "",
    ),
    (
        "type a = I({x: int})\ntype t = | ...a | B",
        "type t = I({x: int}) | B\ntype a = I({x: int})",
        "",
    ),
    (
        "type rec t<_> = I({x: int}): t<int>",
        "type rec t<_> = I({x: int}): t<int>",
        "",
    ),
    (
        "type rec t<_> = I({x: 'a, y: 'a}): t<int>",
        "type rec t<_> = I({x: 'b, y: 'c}): t<int>",
        "ConstructorRecord { have: 0, len: 1 } MemberType { have: 1 }",
    ),
    ("type t = {x: {y: int}}", "type t = {x: {y: int}}", ""),
    (
        "type t = {x: {y: int}}",
        "type t = {x: {y: string}}",
        "MemberType { have: 0 }",
    ),
    (
        "@unboxed type t = I({x: int})",
        "@unboxed type t = I({x: int})",
        "",
    ),
    ("type t = private I({x: int})", "type t = I({x: int})", ""),
    ("type t", "type t = I({x: int})", ""),
    (
        "@tag(\"k\") type t = I({x: int})",
        "type t = I({x: int})",
        "TagName",
    ),
    (
        "exception E({x: int, y: string})",
        "exception E({x: int, y: string})",
        "= E@0",
    ),
    (
        "exception E({x: int})",
        "exception E({x: string})",
        "differs E",
    ),
    ("exception E({x: int})", "exception E(int)", "differs E"),
    ("exception E(int)", "exception E({x: int})", "differs E"),
    (
        "exception E({x: int})",
        "exception E({mutable x: int})",
        "differs E",
    ),
];

/// The differences between two declarations, in OCaml's order.
#[test]
fn types_are_included_as_ocaml_includes_them() {
    let mut wrong = Vec::new();
    for &(want, have, expected) in TYPES {
        let got = shown(&mut side_of(want), have);
        let expected = if expected.is_empty() { "= " } else { expected };
        if got != expected {
            wrong.push(format!(
                "{want}\n / {have}\n  expected {expected}, got {got}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A value of the wanted signature names the structure's types, whatever the order.
#[test]
fn a_value_names_the_types_of_the_structure() {
    let f = "type t\nlet f = (x: t) => x";
    let before = "let f = (x: int) => x\ntype t = int";
    assert_eq!(shown(&mut side_of(f), before), "= f@0");
    let other = "let f = (x: int) => x\ntype t = string";
    assert_eq!(shown(&mut side_of(f), other), "differs f");
    let hidden = "type t = int\ntype u = t\nlet f = (x: u) => x";
    assert_eq!(shown(&mut side_of(f), hidden), "= f@0");
}

/// A hidden module is none of the structure, and its types are abstract no longer than the
/// two are compared.
#[test]
fn a_hidden_module_is_missing() {
    let hidden = "@internal.local module A = {type u = int}\nmodule B = A";
    assert_eq!(shown(&mut side_of("module A = {}"), hidden), "missing 1");
    let array = "@internal.local module A = {type g<'a> = array<'a>}\nlet x: A.g<int> = [1]";
    assert_eq!(shown(&mut side_of("let x = [1]"), array), "differs x");
    let types = format!("{hidden}\ntype t = B.u\nlet x: A.u = 1");
    assert_eq!(shown(&mut side_of("let x = 1"), &types), "differs x");
    assert_eq!(
        shown(&mut side_of("let y = 1"), &(types + "\nlet y = 2")),
        "y@2"
    );
}

/// Warning 3 for what the structure deprecates and the signature does not, before the
/// comparison and in the order of the signature.
#[test]
fn an_inclusion_tells_what_is_deprecated() {
    use super::scope::WarningKind;
    let cases = [
        (
            "let x = 1\ntype t\ntype v = A | B",
            "@deprecated(\"x\") let x = 1\n@deprecated(\"t\") type t = int\ntype v = @deprecated(\"A\") A | B",
            "x t A",
        ),
        (
            "@deprecated(\"other\") let x = 1",
            "@deprecated(\"x\") let x = 1",
            "",
        ),
        (
            "@deprecated({reason: \"r\"}) let x = 1",
            "@deprecated(\"x\") let x = 1",
            "",
        ),
        ("let x = 1", "@deprecated let x = 1", "x"),
        ("let x = 1", "@deprecated({reason: \"r\"}) let x = 1", "x"),
        // A use of these does not warn.
        (
            "let x = 1\ntype v = A",
            "@deprecated({migrate: y()}) let x = 1\ntype v = @deprecated({migrate: y()}) A",
            "x A",
        ),
        // Also when the item differs.
        ("let x = \"\"", "@deprecated(\"x\") let x = 1", "x"),
        (
            "type t = B | A",
            "type t = @deprecated(\"a\") A | @deprecated(\"b\") B",
            "B A",
        ),
        // What a spread gives is deprecated as where it is written.
        (
            "type u = A | Z | B",
            "type t = | @deprecated({migrate: y()}) A | Z\ntype u = | ...t | B",
            "A",
        ),
        (
            "type u = A | C | D | Z | B",
            "type u = | ...Dep.t | B",
            "A C D",
        ),
    ];
    let dep = "type t = | @deprecated({migrate: y()}) A | @deprecated(\"no\") C | @deprecated({}) D | Z";
    for (want, have, expected) in cases {
        let mut side = Library::new(&[("Dep", dep), ("Want", want)]).worker();
        let (_, told) = included(&mut side, have, |side, _| {
            let scopes = &side.worker.scopes;
            let rows = scopes.warnings.iter();
            let told = rows.filter(|row| row.kind == WarningKind::DeprecatedInclusion);
            told.map(|row| {
                assert_eq!(row.loc, NONE, "at the file");
                text(scopes, scopes.binders.key[row.a as usize])
            })
            .collect::<Vec<_>>()
        });
        assert_eq!(told.join(" "), expected, "{want} / {have}");
    }
}

/// What warning 37 reads of a constructor: exported, exported through a private type,
/// or not at all (compiler/ml/includecore.ml:616-630).
#[test]
fn an_inclusion_marks_the_constructors() {
    use super::scope::{BinderKind, PATTERN, PRIVATIZE};
    let cases = [
        ("type t = A | B", POSITIVE),
        ("type t = private A | B", PRIVATIZE),
        ("type t", 0),
        // Marked before the difference is found.
        ("type t = A", POSITIVE),
    ];
    for (want, expected) in cases {
        let (_, bits) = included(&mut side_of(want), "type t = A | B", |side, _| {
            let scopes = &side.worker.scopes;
            let first = scopes.frozen.binders as usize;
            let all = first..scopes.binders.kind.len();
            let constructors = all.filter(|&at| scopes.binders.kind[at] == BinderKind::Constructor);
            constructors
                .map(|at| scopes.binders.used[at] & (POSITIVE | PATTERN | PRIVATIZE))
                .collect::<Vec<_>>()
        });
        assert_eq!(bits, [expected; 2], "{want}");
    }
}

/// A second unit in the worker, after one that was refused in the middle of its
/// inclusion, does not find the first one's types behind the names of `Want`:
/// [`included`] asks that no entry is left on any exit.
#[test]
fn the_types_of_a_refused_unit_are_taken_back() {
    let mut side = side_of("type t\nlet one = 1\ntype u = t");
    // A type of the unit behind each type of `Want` it has, and each path read by the
    // comparison, which goes in the order of `Want`: `int` at `one`, `t` at `u`.
    let live = |side: &NewSide, _: &Includes| side.worker.st.foreign.live();
    let refused = "type t = int\nlet one = \"\"\ntype u = int";
    assert_eq!(included(&mut side, refused, live), (Err(Stop::Error), 3));
    let missing = included(&mut side, "type u = int", live);
    assert_eq!(missing, (Err(Stop::Error), 1));
    let accepted = "type u = string\ntype t = string\nlet one = 1";
    assert_eq!(included(&mut side, accepted, live), (Ok(()), 4));
    let differs = "type t = int\nlet one = 1\ntype u = string";
    assert_eq!(included(&mut side, differs, live), (Err(Stop::Error), 4));
    let again = "type t = string\nlet one = 1\ntype u = string";
    assert_eq!(included(&mut side, again, live), (Ok(()), 4));
}

/// The type an interface names several times is the unit's own, also for a worker that
/// has read the interface for another unit, or for this one with its types in other
/// places: neither the stand-in nor what a path names is left from before.
#[test]
fn a_path_of_an_interface_names_the_type_of_the_unit_of_now() {
    const ONE: &str = "let one = (x: t, _: t) => x";
    let mut side = side_of(&format!("type t\n{ONE}"));
    let answer = |side: &mut NewSide, have: &str| included(side, have, |_, _| ()).0;
    let user = |side: &mut NewSide| {
        let (arena, structure) = parsed("let f = (x: Want.t) => Want.one(x, x)");
        let checked = side
            .worker
            .check_unit(&unit_of(&arena, &structure), &mut side.units);
        checked.map(drop)
    };
    for _ in 0..2 {
        assert_eq!(answer(&mut side, &format!("type t = int\n{ONE}")), Ok(()));
        assert_eq!(user(&mut side), Ok(()));
        // `z` has the type index that `t` had.
        let moved = "type z = int\ntype t = string";
        assert_eq!(answer(&mut side, &format!("{moved}\n{ONE}")), Ok(()));
        let other = format!("{moved}\nlet one = (x: z, _: z) => x");
        assert_eq!(answer(&mut side, &other), Err(Stop::Error));
        assert_eq!(user(&mut side), Ok(()));
    }
}

/// Ten times the members, types or private steps are ten times the steps. Fields
/// that differ in a type are not here: they are n * n, as in OCaml.
#[test]
fn a_declaration_is_linear_in_its_members() {
    let list = |n: u32, one: &dyn Fn(u32) -> String| (0..n).map(one).collect::<String>();
    let variant = |n, name: &str| {
        format!(
            "type t<'a> ={}",
            list(n, &|at| format!(" | {name}{at}('a)"))
        )
    };
    let reversed = |n: u32| {
        format!(
            "type t<'a> ={}",
            list(n, &|at| format!(" | C{}('a)", n - 1 - at))
        )
    };
    let record = |n| format!("type t<'a> = {{{}}}", list(n, &|at| format!("f{at}: 'a, ")));
    let types = |n| list(n, &|at| format!("type t{at} = int\n"));
    let opaque = |n| list(n, &|at| format!("type t{at}\n"));
    let chain = |n: u32| {
        let steps = list(n, &|at| format!("type t{} = t{at}\n", at + 1));
        format!("type t0 = int\n{steps}type t = t{n}")
    };
    type Case<'a> = (&'a str, &'a dyn Fn(u32) -> (String, String), bool);
    let cases: [Case<'_>; 6] = [
        (
            "constructors",
            &|n| (variant(n, "C"), variant(n, "C")),
            true,
        ),
        ("renamed", &|n| (variant(n, "D"), variant(n, "C")), false),
        ("reversed", &|n| (reversed(n), variant(n, "C")), false),
        ("fields", &|n| (record(n), record(n)), true),
        ("types", &|n| (opaque(n), types(n)), true),
        (
            "chain",
            &|n| ("type t = private int".to_string(), chain(n)),
            true,
        ),
    ];
    for (name, texts, accepted) in cases {
        let steps_of = |n: u32| {
            let (want, have) = texts(n);
            let mut side = side_of(&want);
            let whole = |side: &mut NewSide| {
                steps::scope(|| assert_eq!(included(side, &have, |_, _| ()).0.is_ok(), accepted))
            };
            whole(&mut side);
            whole(&mut side)
        };
        let (small, large) = (steps_of(300), steps_of(3_000));
        assert!(large <= 10 * small + 3_000, "{name}: {small} {large}");
    }
}

/// Private types and types that repeat others: a group of n that name each other, and
/// a chain in which each repeats the one before. The kernel expands a private type that
/// repeats another at each comparison of its members.
#[test]
fn private_and_repeated_types_are_linear() {
    use super::r5a3_tests::linear;
    let group = |n: usize, one: &dyn Fn(usize) -> String| {
        let all =
            (0..n).map(|at| format!("{} {}\n", if at == 0 { "type rec" } else { "and" }, one(at)));
        all.collect::<String>()
    };
    let next = |at: usize, n: usize| (at + 1) % n;
    let private = |n: usize| {
        group(n, &|at| {
            format!("t{at} = private A{at} | B{at}(t{})", next(at, n))
        })
    };
    linear("private variants", private, true, 100);
    let chain = |n: usize| {
        group(n, &|at| match at {
            0 => "t0 = private int".to_string(),
            _ => format!("t{at} = private t{}", at - 1),
        })
    };
    linear("a chain of private types", chain, true, 100);
    for private in ["", "private "] {
        let repeated = |n: usize| {
            let all = |own: &str, other: &str| {
                group(n, &|at| {
                    let other = other.replace('#', &at.to_string());
                    format!("{own}{at} = {other}A{at} | B{at}({own}{})", next(at, n))
                })
            };
            all("u", "") + &all("t", &format!("u# = {private}"))
        };
        linear("repeated types", repeated, true, 200);
    }
}

/// `type rec t = X.t = private A | B(t)`, a thousand times over: each repeats the one
/// before. OCaml compares two of its members by their expansions, which are as long.
#[test]
fn a_chain_of_repeated_private_types_ends() {
    let steps_at = |n: usize| {
        let mut text = "type rec t0 = A | B(t0)\n".to_string();
        for at in 1..=n {
            text += &format!("type rec t{at} = t{} = private A | B(t{at})\n", at - 1);
        }
        let (arena, structure) = parsed(&text);
        let mut side = NewSide::new();
        let unit = unit_of(&arena, &structure);
        steps::scope(|| {
            let answer = side.worker.walk(&unit, &mut side.units);
            assert_eq!(answer, Ok(()));
        })
    };
    let (small, large) = (steps_at(100), steps_at(1_000));
    println!("{small} steps at 100, {large} at 1,000");
    assert!(large <= 110 * small, "{small} {large}");
}

/// The place of the error when weak variables got their types before the inclusion
/// failed: the text there in the implementation, or none for an error of the file. OCaml was
/// asked for each, and says the same place.
#[test]
fn a_refused_inclusion_has_the_place_of_the_item() {
    use crate::parse_arena::LocIdx;
    const TYPES: &str = "type cell<'a> = {mutable contents: 'a}\ntype opt<'a> = N | S('a)\n";
    const R: &str = "let r = {contents: N}";
    for (interface, implementation, place) in [
        (
            "let r: cell<opt<int>> = {contents: N}\nlet s: cell<opt<string>> = {contents: N}",
            format!("{R}\nlet s = r"),
            Some("s"),
        ),
        (
            "let s: cell<opt<string>> = {contents: N}\nlet r: cell<opt<int>> = {contents: N}",
            format!("{R}\nlet s = r"),
            Some("r"),
        ),
        (
            "let r: (cell<opt<int>>, int) = ({contents: N}, 1)",
            "let q = {contents: N}\nlet r = (q, \"a\")".to_string(),
            Some("r"),
        ),
        (
            "let r: cell<opt<int>> = {contents: N}\ntype u = int",
            format!("{R}\ntype u = string"),
            Some("type u = string"),
        ),
        (
            "let r: cell<opt<int>> = {contents: N}\nexception E(int)",
            format!("{R}\nexception E(string)"),
            None,
        ),
        // Below a module the place is the file.
        (
            "module M = {let x = 1}",
            "module M = {let x = \"a\"}".to_string(),
            None,
        ),
        (
            "module M = {type t = A}\nlet y = 1",
            "module M = {type t = A}\nlet y = \"a\"".to_string(),
            Some("y"),
        ),
        (
            "let r: cell<opt<int>> = {contents: N}\nlet t = 1\nlet u = 1",
            R.to_string(),
            None,
        ),
    ] {
        let mut side = Library::new(&[("Case", &format!("{TYPES}{interface}"))]).worker();
        let text = format!("{TYPES}{implementation}");
        let (arena, structure) = parsed(&text);
        let unit = Unit {
            has_interface: true,
            ..unit_of(&arena, &structure)
        };
        let answer = side.worker.walk(&unit, &mut side.units);
        assert_eq!(answer, Err(Stop::Error), "{text}");
        let error = side.worker.w.error.expect("an error");
        assert_eq!(error.kind, ErrorKind::NotIncluded, "{text}");
        let found = (error.loc != NONE).then(|| {
            let loc = LocIdx(error.loc);
            &text[arena.loc_start(loc).cnum as usize..arena.loc_end(loc).cnum as usize]
        });
        assert_eq!(found, place, "{text}");
        side.worker.reset();
    }
}

/// The items of another unit's module have the places they have in that unit, where an
/// external has none.
#[test]
fn the_coercion_of_a_module_of_another_unit_has_its_places() {
    let dep = "external f: int => int = \"f\"\nlet a = 1\nexception E\ntype t = A\nmodule I = {let p = 1\nlet q = 2}\nmodule L = I\nlet last = \"z\"";
    let mut wrong = Vec::new();
    for (want, have, expected) in [
        (
            "module N = {let last = \"\"\nexception E}",
            "module N = Dep",
            "N@0={last@4 E@1}",
        ),
        (
            "module N = {module I = {let q = 1}\nlet a = 1\nmodule L = {let q = 1}}",
            "let z = 1\nmodule N = Dep",
            "N@1={I@2{q@1} a@0 L@3={q@1}}",
        ),
        (
            "module N = {let f = (x: int) => x\nlet a = 1}",
            "module N = Dep",
            "N@0={f! a@0}",
        ),
        (
            "module N = {let p = 1\nlet q = 1}",
            "module N = Dep.L",
            "N@0=",
        ),
        (
            "module N = {let a = 1\nexception E\nmodule I = {let p = 1\nlet q = 2}\nmodule L = I\nlet last = \"\"}",
            "module N = Dep",
            "N@0=",
        ),
        (
            "module N = {let a = 1\nmodule I = {let r = 1}}",
            "module N = Dep",
            "missing 1",
        ),
        (
            "module N = {let last = 1}",
            "module N = Dep",
            "differs last",
        ),
        (
            "module N = {let a = 1}\nmodule P = {let a = 1}",
            "module N = Dep\nmodule P = Far",
            "N@0={a@0} P@1={a@1}",
        ),
    ] {
        let far = "let last = 1\nlet a = 1";
        let mut side = Library::new(&[("Want", want), ("Dep", dep), ("Far", far)]).worker();
        let found = shown(&mut side, have);
        if found != expected {
            wrong.push(format!("{want}\n / {have}\n  {found}, not {expected}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A module that keeps its items in their places changes nothing, however deep, and one
/// that does not says where each is. A value that a later one hides has no place in a
/// module.
#[test]
fn the_coercion_of_a_module_is_inside_of_it() {
    let mut wrong = Vec::new();
    for (want, have, expected) in [
        ("module M = {let x = 1}", "module M = {let x = 2}", "= M@0"),
        (
            "module M = {let x = 1}",
            "module M = {let y = 2\nlet x = 2}",
            "M@0{x@1}",
        ),
        (
            "module M = {let x = 1}",
            "module M = {let x = 2\nlet x = 3}",
            "= M@0",
        ),
        (
            "module M = {let x = 1}",
            "let z = 0\nmodule M = {type t = A\nlet x = 2}",
            "M@1",
        ),
        (
            "module M = {let a = 1\nmodule N = {let x = 1}\nlet b = 1}\nlet c = 1",
            "let c = 1\nmodule M = {let b = 1\nmodule N = {let w = 1\nlet x = 1}\nlet a = 1}",
            "M@1{a@2 N@1{x@1} b@0} c@0",
        ),
        (
            "module A = {let x = 1}\nmodule B = {let x = 1}",
            "module A = {let v = 1\nlet x = 1}\nmodule B = {let x = 1\nlet v = 1}",
            "A@0{x@1} B@1{x@0}",
        ),
        (
            "module M = {let f = (x: int) => x\nexception E}",
            "module M = {external f: int => int = \"f\"\nexception E}",
            "M@0{f! E@0}",
        ),
        (
            "module M = {let x = 1}",
            "module M = {module N = {let x = 1}}",
            "missing 1",
        ),
        (
            "module M = {let x = 1}",
            "module M = {let x = \"a\"}",
            "differs x",
        ),
        (
            "module N = {let x = 1}",
            "module M = {let x = 1}\nmodule N = M",
            "N@1=",
        ),
        (
            "module N = {let x = 1}",
            "module M = {let y = 1\nlet x = 1}\nmodule N = M",
            "N@1={x@1}",
        ),
        (
            "module M = {}\nmodule N = M",
            "module M = {}\nmodule N = M",
            "= M@0 N@1",
        ),
        (
            "module N = {module I = {}\nmodule J = {}}",
            "module M = {module I = {}\nmodule J = I}\nmodule N = M",
            "N@1={I@0 J@1=}",
        ),
        (
            "module M = {}\nmodule N = M",
            "module N = {}\nmodule M = N",
            "differs N",
        ),
    ] {
        let found = shown(&mut side_of(want), have);
        if found != expected {
            wrong.push(format!("{want}\n / {have}\n  {found}, not {expected}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The runtime items of a module in the order of their binders are those of OCaml's
/// signature in its order (compiler/ml/typedtree.ml:497-529), which is the order of
/// the fields of the JavaScript object: a field by its place in the type, an alias
/// after what it names, an or-pattern by its left side.
#[test]
fn the_binders_of_a_module_are_in_the_order_of_its_signature() {
    use super::scope::BinderKind;
    let have = "module M = {
  type r = {r: int, s: int}
  type v = A(int, int) | B(int, int)
  let {s: b, r: a} = {r: 1, s: 2}
  let (y, z) as w = (3, 4)
  let (A(p, q) | B(q, p)) = A(5, 6)
  module N = {let n = 1}
  let last = 7
}";
    let (arena, structure) = parsed(have);
    let mut side = NewSide::new();
    let unit = unit_of(&arena, &structure);
    let NewSide { worker, units, .. } = &mut side;
    worker.walk(&unit, units).expect("accepted");
    let scopes = &worker.scopes;
    let named = |at: u32| {
        scopes
            .names
            .text(Name(scopes.binders.key[at as usize] >> 3))
    };
    let module = (scopes.frozen.binders..scopes.binders.len())
        .find(|&at| named(at) == "M")
        .expect("bound");
    let table = scopes.tables[scopes.binders.payload[module as usize] as usize];
    let members = &scopes.members[table.first as usize..][..table.len as usize];
    let kind = |at: u32| scopes.binders.kind[at as usize];
    let runtime = members.iter().map(|member| member.target);
    let mut runtime: Vec<u32> = runtime
        .filter(|&at| matches!(kind(at), BinderKind::Let | BinderKind::Module))
        .collect();
    runtime.sort_unstable();
    let names: Vec<&str> = runtime.into_iter().map(named).collect();
    assert_eq!(names, ["a", "b", "y", "z", "w", "p", "q", "N", "last"]);
}

/// Twice as many items are twice the steps, in the same order, in reverse, and when
/// each name is there twice.
#[test]
fn an_inclusion_is_linear_in_its_items() {
    let steps_of = |n: u32, reversed: bool, twice: bool| {
        let line = |at: u32| format!("let v{at} = {at}\n");
        let want: String = (0..n).map(line).collect();
        let mut have: String = match reversed {
            true => (0..n).rev().map(line).collect(),
            false => want.clone(),
        };
        if twice {
            have = format!("{have}{have}");
        }
        let mut side = side_of(&want);
        // The first time the worker reads `Want`.
        let whole = |side: &mut NewSide| {
            steps::scope(|| assert_eq!(included(side, &have, |_, _| ()).0, Ok(())))
        };
        whole(&mut side);
        whole(&mut side)
    };
    for (reversed, twice) in [(false, false), (true, false), (true, true)] {
        let (small, large) = (
            steps_of(1_000, reversed, twice),
            steps_of(10_000, reversed, twice),
        );
        assert!(
            large <= 10 * small + 1_000,
            "{small} {large} {reversed} {twice}"
        );
    }
}

#[test]
fn sizes() {
    assert_eq!(std::mem::size_of::<Wanted>(), 8);
    assert_eq!(std::mem::size_of::<How>(), 8);
    assert_eq!(std::mem::size_of::<Included>(), 20);
}
