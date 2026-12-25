//! Tests of the inclusion in a published signature (R6f, CHECKER_REWRITE.md
//! 10.27). The wanted signature is that of the unit `Want`, written as an
//! implementation: abstract types, externals and values.

use super::decl_oracle::{Library, NewSide, parsed, unit_of};
use super::graph::NONE;
use super::include::{How, Includes, Mismatch, Wanted};
use super::module::Structure;
use super::name_table::Name;
use super::scope::Scopes;
use super::walk::Walker;
use super::walk::typetexp::Annot;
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
    let whole = Structure {
        log: worker.scopes.frozen.log,
        first: worker.scopes.frozen.binders,
    };
    let mut walker = Walker {
        annot: Annot {
            c: &mut worker.c,
            scopes: &mut worker.scopes,
            arena: &arena,
            st: &mut worker.st,
            units: &mut side.units,
        },
        decls: &mut worker.decls,
        w: &mut worker.w,
        unit: unit.items,
    };
    let want = Wanted {
        unit: unit_index,
        signature,
    };
    let answer = includes.include(&mut walker, whole, want);
    let read = read(side, &includes);
    side.worker.reset();
    assert_eq!(side.worker.st.foreign.live(), 0, "{have}");
    (answer, read)
}

/// The coercion as `name@position`, `!` after an external that becomes a value; or
/// the mismatch as `missing n` or `differs name`.
fn shown(side: &mut NewSide, have: &str) -> String {
    let (answer, shown) = included(side, have, |side, includes| {
        let scopes = &side.worker.scopes;
        let name = |binder: u32| text(scopes, scopes.binders.key[binder as usize]);
        match includes.mismatch {
            Some(Mismatch::Missing { count, .. }) => format!("missing {count}"),
            Some(Mismatch::Value { have, .. }) => format!("differs {}", name(have.0)),
            None => {
                let rows = includes.rows.iter().map(|row| {
                    let external = matches!(row.how, How::External(_));
                    assert_eq!(external, row.position == NONE);
                    match external {
                        true => format!("{}!", name(row.have.0)),
                        false => format!("{}@{}", name(row.have.0), row.position),
                    }
                });
                let rows = rows.collect::<Vec<_>>().join(" ");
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

/// A second unit in the worker, after one that was refused in the middle of its
/// inclusion, does not find the first one's types behind the names of `Want`. The
/// types themselves are not compared yet, so both declare the type after the values:
/// the pairs are written before the first comparison, and [`included`] asks that
/// none is left on either exit.
#[test]
fn the_types_of_a_refused_unit_are_taken_back() {
    let mut side = side_of("type t\nlet one = 1\ntype u");
    let refused = "type t = int\nlet one = \"\"\ntype u = string";
    let declined = Err(Stop::Declined(super::Declined::Interface));
    let first = included(&mut side, refused, |side, _| side.worker.st.foreign.live());
    assert_eq!(first, (declined, 2));
    let missing = included(&mut side, "type u = int", |side, _| {
        side.worker.st.foreign.live()
    });
    assert_eq!(missing, (Err(Stop::Error), 1));
    let again = included(
        &mut side,
        "type u = int\ntype t = u\nlet one = 1",
        |side, _| side.worker.st.foreign.live(),
    );
    assert_eq!(again, (declined, 2));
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
    assert_eq!(std::mem::size_of::<super::include::Included>(), 20);
}
