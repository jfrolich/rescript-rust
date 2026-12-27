//! Who answers a pattern of a GADT what the kernel does not know: a new abstract type,
//! and whether two declarations can be one type (CHECKER_REWRITE 10.29, decision 363).
//! (R6c, slice 3b)

use std::cmp::Ordering;

use super::decl::{
    ABSTRACT, DeclRow, Decls, MEMBER_MUTABLE, MEMBER_OPTIONAL, NO_DECL, OPEN, RECORD, RECORD_ARRAY,
    VARIANT,
};
use super::graph::{NONE, Node};
use super::members::Run;
use super::name_table::Name;
use super::outside::{Completion, DeclMatch, Declines, Outside};
use super::scope::{Scopes, UnitSource};
use super::segment::RecordRepresentationRow;
use super::unify::{Checker, Clash};
use super::walk::typetexp::{Annot, AnnotState};
use super::{Declined, Stop};
use crate::parse_arena::ParseArena;

/// The declarations of a unit being checked, without its [`Checker`]. About packages it
/// answers nothing, as [`Declines`].
pub struct Declarations<'a> {
    pub scopes: &'a mut Scopes,
    pub decls: &'a mut Decls,
    pub st: &'a mut AnnotState,
    pub units: &'a mut dyn UnitSource,
    pub arena: &'a ParseArena,
}

/// How a record is represented, as far as declarations can differ
/// (`same_record_representation`, compiler/ml/types.ml:329-341).
#[derive(PartialEq, Eq)]
enum Represented {
    Regular,
    Array,
    Unboxed,
}

impl Declarations<'_> {
    /// `mcomp_type_decl` of two different types from `match (decl.type_kind, ..)` on
    /// (compiler/ml/ctype.ml:2026-2078). The names, numbers and flags of the members are
    /// compared before their types are pushed: any difference is one clash. 1 step a
    /// pair of members; the first time for one of another unit its translation.
    fn members(&mut self, c: &mut Checker, left: u32, right: u32) -> Result<DeclMatch, Stop> {
        let annot = &mut Annot {
            c,
            scopes: &mut *self.scopes,
            arena: self.arena,
            st: &mut *self.st,
            units: &mut *self.units,
        };
        let runs = [left, right].map(|owner| self.decls.members_of(annot, owner));
        let [one, other] = runs;
        let kinds = match (one.kind, other.kind) {
            (OPEN, OPEN) => return Ok(DeclMatch::Members),
            (VARIANT, VARIANT) => true,
            (RECORD, RECORD) => {
                represented(self.decls, annot, left, one)
                    == represented(self.decls, annot, right, other)
            }
            _ => false,
        };
        if !kinds || one.len != other.len {
            return Ok(DeclMatch::Clash);
        }
        for at in 0..one.len {
            #[cfg(test)]
            super::steps::tick();
            let one = self.decls.member_at(annot, left, at)?;
            let other = self.decls.member_at(annot, right, at)?;
            let [one, other] = [one, other].map(|at| self.decls.members[at as usize]);
            let flags = MEMBER_MUTABLE | MEMBER_OPTIONAL;
            if one.name != other.name
                || (one.flags ^ other.flags) & flags != 0
                || one.types().len() != other.types().len()
                || one.stated().is_some() != other.stated().is_some()
            {
                return Ok(DeclMatch::Clash);
            }
            // The result first (`cd_res`, 2051).
            let results = one.stated().zip(other.stated());
            for (one, other) in results.into_iter().chain(one.types().zip(other.types())) {
                let types = &self.decls.types;
                annot.c.push_compatible(types[one], types[other]);
            }
        }
        Ok(DeclMatch::Members)
    }
}

/// O(1).
fn represented(decls: &Decls, annot: &Annot<'_>, owner: u32, run: Run) -> Represented {
    let array = if run.row == NONE {
        decls.row_of(owner).flags & RECORD_ARRAY != 0
    } else {
        let row = annot.st.foreign.rows[run.row as usize];
        let pools = &annot.scopes.units[row.unit as usize].segment.signature;
        let details = pools.type_details[row.declaration as usize];
        let represented = pools.record_representations[details.representation as usize];
        represented == RecordRepresentationRow::Array
    };
    match (run.unboxed, array) {
        (true, _) => Represented::Unboxed,
        (false, true) => Represented::Array,
        (false, false) => Represented::Regular,
    }
}

impl Outside for Declarations<'_> {
    fn packages(&mut self, c: &mut Checker) -> Result<(), Clash> {
        Declines.packages(c)
    }

    fn compare_names(&mut self, c: &mut Checker, left: u32, right: u32) -> Ordering {
        Declines.compare_names(c, left, right)
    }

    fn complete(&mut self, c: &mut Checker, path: u32, name: u32, level: u32) -> Completion {
        Declines.complete(c, path, name, level)
    }

    fn compatible(&mut self, c: &mut Checker, left: Node, right: Node) -> bool {
        Declines.compatible(c, left, right)
    }

    fn same_path(&mut self, c: &mut Checker, left: u32, right: u32) -> bool {
        Declines.same_path(c, left, right)
    }

    fn subtype(&mut self, c: &mut Checker, left: Node, right: Node) -> bool {
        Declines.subtype(c, left, right)
    }

    /// A row of [`Decls::rows`] under the next name. No binder: nothing the source
    /// writes names it. O(1) and the name.
    fn fresh_abstract(&mut self, c: &mut Checker, name: u32) -> Result<u32, Clash> {
        let variable = (name != NONE).then_some(Name(name));
        let names = &mut self.scopes.names;
        let name = self.st.vars.abstract_names.reified(names, variable);
        Ok(self.decls.abstract_row(c, name))
    }

    fn compare(&mut self, c: &mut Checker, left: u32, right: u32) -> DeclMatch {
        self.members(c, left, right).unwrap_or_else(|stop| {
            c.decline(match stop {
                Stop::Declined(declined) => declined,
                // A member that was published has no error of its own.
                Stop::Error | Stop::General => Declined::GadtMatch,
            });
            DeclMatch::Clash
        })
    }
}

impl Decls {
    /// The declaration of an abstract type `name` that a pattern makes, whose row of
    /// `Checker::types` is pushed next: its type index. Amortized O(1).
    pub(super) fn abstract_row(&mut self, c: &Checker, name: Name) -> u32 {
        let type_index = c.types.rows.len() as u32;
        self.rows.resize(type_index as usize, NO_DECL);
        self.rows.push(DeclRow {
            kind: ABSTRACT,
            name,
            members: self.members.len() as u32,
            ..NO_DECL
        });
        type_index
    }
}

#[cfg(test)]
mod tests {
    use super::super::decl::own_type;
    use super::super::decl_oracle::{Library, NewSide, parsed, unit_of};
    use super::super::graph::VAR;
    use super::super::steps;
    use super::*;

    /// Two declarations of a type `t`, and whether OCaml accepts
    /// `(x: eq<A.t, B.t>) => switch x {| Refl => 1}` over them, with
    /// `type rec eq<_, _> = Refl: eq<'a, 'a>`: for `t` in two modules, and with the second
    /// the file's own. `None`: an inline record, which declines here.
    const PAIRS: &[(&str, &str, Option<bool>)] = &[
        ("t = {x: int}", "t = {x: int}", Some(true)),
        ("t = {x: int}", "t = {x: string}", Some(false)),
        ("t = {x: int}", "t = {y: int}", Some(false)),
        ("t = {x: int}", "t = {mutable x: int}", Some(false)),
        ("t = {x: int}", "t = {x?: int}", Some(false)),
        ("t = {x: int}", "t = {x: int, y: int}", Some(false)),
        ("t = {x: int, y: int}", "t = {y: int, x: int}", Some(false)),
        ("t = A(int) | B", "t = A(int) | B", Some(true)),
        ("t = A(int) | B", "t = A(string) | B", Some(false)),
        ("t = A(int) | B", "t = A(int) | C", Some(false)),
        ("t = A(int) | B", "t = A(int)", Some(false)),
        ("t = A(int) | B", "t = B | A(int)", Some(false)),
        ("t = A(int, int)", "t = A(int)", Some(false)),
        ("t = A((int, int))", "t = A(int, int)", Some(false)),
        ("t = A | B", "t = {x: int}", Some(false)),
        ("t = ..", "t = ..", Some(true)),
        ("t = ..", "t = A | B", Some(false)),
        ("t = {@as(\"0\") x: int}", "t = {x: int}", Some(false)),
        (
            "t = {@as(\"0\") x: int}",
            "t = {@as(\"0\") x: int}",
            Some(true),
        ),
        ("t = {@as(\"z\") x: int}", "t = {x: int}", Some(true)),
        ("@unboxed t = {x: int}", "t = {x: int}", Some(false)),
        ("@unboxed t = {x: int}", "@unboxed t = {x: int}", Some(true)),
        ("@unboxed t = A(int)", "t = A(int)", Some(true)),
        ("t = private {x: int}", "t = {x: int}", Some(true)),
        ("@tag(\"k\") t = A(int) | B", "t = A(int) | B", Some(true)),
        ("rec t = A(int): t | B", "rec t = A(int) | B", Some(false)),
        ("rec t = A(int): t | B", "rec t = A(int): t | B", Some(true)),
        ("t = A(array<int>)", "t = A(array<string>)", Some(false)),
        ("t = A({x: int})", "t = A({x: int})", None),
        ("t", "t", Some(true)),
        ("t", "t = A | B", Some(true)),
        ("t = option<int>", "t = A | B", Some(false)),
        ("t", "t = int", Some(true)),
        ("t = int", "t = string", Some(false)),
        ("t = A | B", "t = int", Some(false)),
        ("t = None | Some(int)", "t = option<int>", Some(false)),
    ];

    /// `type` with the attribute before it.
    fn written(declaration: &str) -> String {
        match declaration.split_once(" t =") {
            Some((attribute, rest)) if attribute.starts_with('@') => {
                format!("{attribute} type t ={rest}")
            }
            _ => format!("type {declaration}"),
        }
    }

    /// The unit `text` checked in `side`, then `ask` with who answers for it and the type
    /// indexes of its first and last declaration.
    fn asked<R>(
        side: &mut NewSide,
        text: &str,
        ask: impl FnOnce(&mut Checker, &mut Declarations<'_>, [u32; 2]) -> R,
    ) -> R {
        let (arena, structure) = parsed(text);
        let unit = unit_of(&arena, &structure);
        let NewSide { worker, units, .. } = side;
        worker.walk(&unit, units).expect("accepted");
        let groups = &worker.w.groups;
        let ends = [groups[0], groups[groups.len() - 1]].map(|group| group.first);
        let mut outside = Declarations {
            scopes: &mut worker.scopes,
            decls: &mut worker.decls,
            st: &mut worker.st,
            units,
            arena: &arena,
        };
        ask(&mut worker.c, &mut outside, ends)
    }

    /// `mcomp` of the first and the second type of `text`, or why it declines.
    fn compatible(side: &mut NewSide, text: &str) -> Result<bool, Declined> {
        asked(side, text, |c, outside, ends| {
            let [left, right] = ends.map(|at| own_type(&mut c.g, at, &[]));
            let answer = c.mcomp(outside, left, right).is_ok();
            c.declined.map_or(Ok(answer), Err)
        })
    }

    #[test]
    fn two_declarations_are_one_type_where_ocaml_says_so() {
        for &(one, other, expected) in PAIRS {
            let expected = expected.ok_or(Declined::InlineRecord);
            let texts = [one, other].map(written);
            let library = Library::new(&[("A", &texts[0]), ("B", &texts[1])]);
            let both = compatible(&mut library.worker(), "type a = A.t\ntype b = B.t");
            assert_eq!(both, expected, "{texts:?}");
            // An inline record or an extensible type of the unit itself declines where it
            // is declared.
            if expected.is_ok() && other != "t = .." {
                let text = format!("type a = A.t\n{}", texts[1]);
                let own = compatible(&mut library.worker(), &text);
                assert_eq!(own, expected, "{texts:?}, the second of the unit");
            }
        }
    }

    /// The types of the members are of the declarations: parameters are variables there.
    /// The arguments of the two uses are compared too.
    #[test]
    fn the_arguments_are_compared_beside_the_members() {
        let text = "type t<'a> = {x: 'a}";
        let library = Library::new(&[("A", text), ("B", text)]);
        for (uses, expected) in [
            ("type a = A.t<int>\ntype b = B.t<int>", true),
            ("type a = A.t<int>\ntype b = B.t<string>", false),
        ] {
            assert_eq!(
                compatible(&mut library.worker(), uses),
                Ok(expected),
                "{uses}"
            );
        }
    }

    /// Two variables that `reify` takes: a row each, named as OCaml names them, and the
    /// next item begins anew.
    #[test]
    fn a_reified_variable_has_a_declaration() {
        let mut side = NewSide::new();
        let names = asked(&mut side, "type t = int", |c, outside, _| {
            c.newtype_level = 1;
            let a = outside.scopes.names.intern("a");
            let mut names = Vec::new();
            for (item, name) in [(0, a.0), (0, a.0), (0, NONE), (1, a.0)] {
                if item == 1 {
                    outside.st.vars.reset(1);
                }
                let variable = c.g.push(Node {
                    head: VAR,
                    level: 1,
                    a: name,
                    b: 0,
                });
                c.reify(outside, variable).unwrap();
                let made = c.g.repr(variable);
                let row = outside.decls.row_of(c.g.nodes[made.0 as usize].a);
                assert_eq!(row.kind, ABSTRACT);
                names.push(outside.scopes.names.text(row.name).to_string());
            }
            assert_eq!(outside.decls.rows.len(), c.types.rows.len());
            names
        });
        assert_eq!(names, ["$'a", "$'a1", "$0", "$'a"]);
    }

    /// `n` pairs of types whose members are two uses of the next pair: a pair is compared
    /// once, or it would be 2^n. n log n: the name of the next is searched in its unit
    /// (`Segment::lookup_in`).
    #[test]
    fn a_pair_of_types_is_compared_once() {
        let count = |n: usize| {
            let next = |at: usize| format!("t{at} = {{a: t{0}, b: t{0}}}", (at + 1) % n);
            let types = (0..n).map(next).collect::<Vec<_>>().join(" and ");
            let text = format!("type rec {types}");
            let library = Library::new(&[("A", &text), ("B", &text)]);
            let mut side = library.worker();
            asked(
                &mut side,
                "type a = A.t0\ntype b = B.t0",
                |c, outside, ends| {
                    let [left, right] = ends.map(|at| own_type(&mut c.g, at, &[]));
                    steps::scope(|| c.mcomp(outside, left, right).unwrap())
                },
            )
        };
        let (small, large) = (count(100), count(1_000));
        println!("{small} {large}");
        assert!(small >= 100 && large <= 12 * small, "{small} {large}");
    }

    #[test]
    fn comparing_ten_thousand_members_is_linear() {
        let count = |n: usize| {
            let fields = (0..n).map(|at| format!("f{at}: int, "));
            let text = format!("type t = {{{}}}", fields.collect::<String>());
            let library = Library::new(&[("A", &text), ("B", &text)]);
            let mut side = library.worker();
            asked(
                &mut side,
                "type a = A.t\ntype b = B.t",
                |c, outside, ends| {
                    let [left, right] = ends.map(|at| own_type(&mut c.g, at, &[]));
                    steps::scope(|| c.mcomp(outside, left, right).unwrap())
                },
            )
        };
        let (small, large) = (count(1_000), count(10_000));
        assert!(small >= 1_000 && large <= 11 * small, "{small} {large}");
    }
}
