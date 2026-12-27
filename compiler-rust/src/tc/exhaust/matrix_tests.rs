//! The matrices alone: against every value of small types, and their steps.

use super::matrix::*;
use crate::tc::steps;
/// The types: 0 = bool-like {C0, C1}; 1 = {A, B(t0), C(t0,t0)}; 2 = tuple (t1,t0); 3 = int 0..=5 tested by value; 4 = record {t0,t1,t0}
struct T;
impl Types for T {
    fn constructors(&self, o: u32) -> u32 {
        if o == 0 { 2 } else { 3 }
    }
    fn arity(&self, o: u32, p: u32) -> u32 {
        if o == 0 { 0 } else { p }
    }
    fn row(&mut self, _: Node, _: &mut Vec<Tag>) -> RowIs {
        unreachable!()
    }
    fn close(&mut self, _: Node) {}
}
#[derive(Clone, Debug, PartialEq)]
enum V {
    C(u32, Vec<V>),
    T(Vec<V>),
    I(i64),
}
fn values(t: u32) -> Vec<V> {
    fn prod(ts: &[u32]) -> Vec<Vec<V>> {
        ts.iter().fold(vec![vec![]], |acc, &t| {
            acc.iter()
                .flat_map(|a| {
                    values(t).into_iter().map(move |v| {
                        let mut a = a.clone();
                        a.push(v);
                        a
                    })
                })
                .collect()
        })
    }
    match t {
        0 => vec![V::C(0, vec![]), V::C(1, vec![])],
        1 => [vec![], vec![0], vec![0, 0]]
            .iter()
            .enumerate()
            .flat_map(|(i, ts)| prod(ts).into_iter().map(move |a| V::C(i as u32, a)))
            .collect(),
        2 => prod(&[1, 0]).into_iter().map(V::T).collect(),
        3 => (-1..7).map(V::I).collect(),
        4 => prod(&[0, 1, 0]).into_iter().map(V::T).collect(),
        _ => prod(&[2, 3]).into_iter().map(V::T).collect(),
    }
}
struct R(u64);
impl R {
    fn n(&mut self, n: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as u32 % n
    }
}
fn node(m: &mut Matrix, kind: Kind, place: u32, owner: u32, parts: &[u32]) -> u32 {
    let first = m.lists.len() as u32;
    m.lists.extend(parts);
    m.node(Node {
        kind,
        flags: 0,
        len: parts.len() as u32,
        place,
        owner,
        first,
        source: 0,
    })
}
fn gen_pat(m: &mut Matrix, r: &mut R, t: u32, d: u32) -> u32 {
    let k = r.n(10);
    if k < 3 {
        return ANY;
    }
    if k < 5 && d < 3 {
        let a = gen_pat(m, r, t, d + 1);
        let b = gen_pat(m, r, t, d + 1);
        return node(m, Kind::Or, 0, NONE, &[a, b]);
    }
    match t {
        0 => {
            let p = r.n(2);
            node(m, Kind::Construct, p, 0, &[])
        }
        1 => {
            let p = r.n(3);
            let a: Vec<u32> = (0..p).map(|_| gen_pat(m, r, 0, d + 1)).collect();
            node(m, Kind::Construct, p, 1, &a)
        }
        2 => {
            let a = [gen_pat(m, r, 1, d + 1), gen_pat(m, r, 0, d + 1)];
            node(m, Kind::Tuple, 2, NONE, &a)
        }
        3 => {
            let lo = r.n(6) as i64;
            let hi = if r.n(2) == 0 {
                lo
            } else {
                lo + r.n((6 - lo) as u32) as i64
            };
            let place = m
                .ranges
                .iter()
                .position(|&x| x == (lo, hi))
                .unwrap_or_else(|| {
                    m.ranges.push((lo, hi));
                    m.ranges.len() - 1
                });
            node(m, Kind::Int, place as u32, NONE, &[])
        }
        4 => {
            let ts = [0, 1, 0];
            let mut w = vec![];
            for i in 0..3 {
                if r.n(3) > 0 {
                    w.push(i);
                    w.push(gen_pat(m, r, ts[i as usize], d + 1));
                }
            }
            let first = m.lists.len() as u32;
            m.lists.extend(&w);
            m.node(Node {
                kind: Kind::Record,
                flags: 0,
                len: w.len() as u32 / 2,
                place: 3,
                owner: NONE,
                first,
                source: 0,
            })
        }
        _ => {
            let a = [gen_pat(m, r, 2, d + 1), gen_pat(m, r, 3, d + 1)];
            node(m, Kind::Tuple, 2, NONE, &a)
        }
    }
}
fn is(m: &Matrix, p: u32, v: &V) -> bool {
    let n = m.nodes[p as usize];
    let pool = if n.flags & MADE != 0 {
        &m.made
    } else {
        &m.lists
    };
    let part = |i: u32| pool[(n.first + i) as usize];
    match (n.kind, v) {
        (Kind::Any, _) => true,
        (Kind::Or, _) => is(m, part(0), v) || is(m, part(1), v),
        (Kind::Construct, V::C(p, a)) => {
            n.place == *p && a.iter().enumerate().all(|(i, a)| is(m, part(i as u32), a))
        }
        (Kind::Tuple, V::T(a)) => a.iter().enumerate().all(|(i, a)| is(m, part(i as u32), a)),
        (Kind::Record, V::T(a)) => {
            (0..n.len).all(|i| is(m, part(2 * i + 1), &a[(part(2 * i) & !OPTIONAL) as usize]))
        }
        (Kind::Int, V::I(i)) => {
            let (a, b) = m.ranges[n.place as usize];
            a <= *i && *i <= b
        }
        _ => panic!("{n:?} {v:?}"),
    }
}
/// Values of small types counted out: what the matrices say is left, unused or
/// covered is what no pattern matches. OCaml answers with more than is left
/// where the column is of ints, whose other values it does not list.
#[test]
fn answers_are_those_of_all_values() {
    let mut m = Matrix::default();
    let mut r = R(88172645463325252);
    let vals: Vec<Vec<V>> = (0..6).map(values).collect();
    let mut stat = [0u32; 6];
    for round in 0..20_000 {
        m.clear();
        let t = r.n(6);
        let n = 1 + r.n(6) as usize;
        let cases: Vec<u32> = (0..n).map(|_| gen_pat(&mut m, &mut r, t, 0)).collect();
        let guard: Vec<bool> = (0..n).map(|_| r.n(5) == 0).collect();
        let vs = &vals[t as usize];
        let sets: Vec<u128> = cases
            .iter()
            .map(|&c| {
                vs.iter()
                    .enumerate()
                    .fold(0, |s, (i, v)| s | (is(&m, c, v) as u128) << i)
            })
            .collect();
        let all = (1u128 << vs.len()) - 1;
        m.classify(&cases, |i| !guard[i]);
        let cov = (0..n).filter(|&i| !guard[i]).fold(0, |s, i| s | sets[i]);
        let mut rows = vec![];
        m.minimal(&mut T, &cases, &mut rows);
        // get_mins with the pairs themselves
        let mut keep: Vec<usize> = (0..n).filter(|&i| !guard[i]).collect();
        let l = keep.clone();
        keep.retain(|&i| !l.iter().any(|&j| j > i && sets[i] & !sets[j] == 0));
        let k = keep.clone();
        let mut out = vec![];
        for (x, &i) in k.iter().enumerate() {
            if !k[..x].iter().any(|&j| sets[i] & !sets[j] == 0) {
                out.push(cases[i]);
            }
        }
        assert_eq!(rows, out, "round {round}: mins, type {t}");
        if !rows.is_empty() {
            let found = m.exhaust(&mut T, &rows, NONE);
            assert_eq!(found.is_none(), cov == all, "round {round}: exhaust");
            if let Some(f) = found {
                stat[0] += 1;
                let got = vs
                    .iter()
                    .enumerate()
                    .fold(0, |s, (i, v)| s | (is(&m, f, v) as u128) << i);
                assert_eq!(
                    got & cov,
                    0,
                    "round {round}: a value that is matched, type {t}"
                );
                assert_ne!(got, 0);
                if t != 3 && t != 5 {
                    assert_eq!(got, all & !cov, "round {round}: all values left, type {t}");
                }
            }
        }
        for q in 0..n {
            let mut rows = vec![];
            m.minimal_before(&mut T, &cases, q, &mut rows);
            let mut each = vec![];
            m.minimal_before_each(&mut T, &cases, q, &mut each);
            assert_eq!(rows, each, "round {round} case {q}: mins before, type {t}");
            let before = (0..q).filter(|&i| !guard[i]).fold(0, |s, i| s | sets[i]);
            let used = sets[q] & !before != 0;
            let mut v = vec![];
            m.unused(&mut T, &rows, cases[q], &mut v);
            assert_eq!(
                v.contains(&Verdict::Unused),
                !used,
                "round {round} case {q}: used"
            );
            for x in &v {
                if let Verdict::UnusedPart(or, side) = x {
                    stat[2] += 1;
                    assert!(m.nodes[*or as usize].kind == Kind::Or && *side < 2);
                }
            }
            let whole = m.left_of(&mut T, &rows, cases[q]);
            assert_eq!(whole.is_some(), used);
            if let Some(w) = whole {
                if !rows.is_empty() {
                    stat[3] += 1;
                    let got = vs
                        .iter()
                        .enumerate()
                        .fold(0, |s, (i, v)| s | (is(&m, w, v) as u128) << i);
                    assert_eq!(got & sets[q], got, "outside the case");
                    if t != 3 && t != 5 {
                        assert_eq!(
                            got,
                            sets[q] & !before,
                            "round {round} case {q}: what is left, type {t}"
                        );
                    } else {
                        assert_ne!(got & !before, 0);
                    }
                }
            } else {
                stat[1] += 1;
            }
            // a value of the case itself
            let g = m.matches_value(&cases[..q], cases[q]).unwrap();
            let some = (0..q).any(|i| sets[i] & sets[q] != 0);
            if g && !some {
                panic!("round {round}: matches_value");
            }
            if t != 3 && t != 5 {
                assert_eq!(g, some, "round {round}: matches_value");
            }
        }
    }
    assert!(
        stat[0] > 2_000 && stat[1] > 20_000 && stat[2] > 5_000,
        "{stat:?}"
    );
}

struct Wide(u32);
impl Types for Wide {
    fn constructors(&self, _: u32) -> u32 {
        self.0
    }
    fn arity(&self, _: u32, _: u32) -> u32 {
        0
    }
    fn row(&mut self, _: Node, _: &mut Vec<Tag>) -> RowIs {
        unreachable!("no tags")
    }
    fn close(&mut self, _: Node) {}
}

/// A closed row: `#0`, `#1(row)`, and the absent `#2` and `#3(row)`.
struct Tags;
impl Types for Tags {
    fn constructors(&self, _: u32) -> u32 {
        unreachable!("only tags")
    }
    fn arity(&self, _: u32, _: u32) -> u32 {
        unreachable!("only tags")
    }
    fn row(&mut self, _: Node, out: &mut Vec<Tag>) -> RowIs {
        out.extend((0..4).map(|number| Tag {
            number,
            constant: number % 2 == 0,
            unmatched: false,
            absent: number > 1,
        }));
        RowIs {
            closed: true,
            fixed: false,
        }
    }
    fn close(&mut self, _: Node) {}
}

/// A pattern of [`Tags`], or of a pair of them when `pair`. A parent comes before its
/// parts, as [`Matrix::find_empty`] wants it.
fn tag_pattern(m: &mut Matrix, r: &mut R, pair: bool, depth: u32) -> u32 {
    let (kind, place, parts): (_, _, &[bool]) = match r.n(12) {
        0..=2 => return ANY,
        3..=4 if depth < 3 => (Kind::Or, 0, &[pair, pair]),
        _ if pair => (Kind::Tuple, 2, &[false, false]),
        _ => {
            let number = r.n(4);
            let parts: &[bool] = if number % 2 == 1 { &[false] } else { &[] };
            (Kind::Variant, number, parts)
        }
    };
    let made = node(m, kind, place, NONE, &[]);
    if kind == Kind::Variant && place > 1 {
        m.nodes[made as usize].flags = ABSENT;
    }
    let parts: Vec<u32> = parts
        .iter()
        .map(|&pair| match depth < 4 {
            true => tag_pattern(m, r, pair, depth + 1),
            false => ANY,
        })
        .collect();
    m.nodes[made as usize].first = m.lists.len() as u32;
    m.nodes[made as usize].len = parts.len() as u32;
    m.lists.extend(parts);
    made
}

/// With absent tags the cases a later one is compared with are those OCaml finds, and so
/// is what is said of it.
#[test]
fn absent_tags_leave_the_cases_ocaml_compares() {
    let mut m = Matrix::default();
    let mut r = R(88172645463325252);
    let (mut absent, mut unused, mut dropped) = (0, 0, 0);
    for round in 0..20_000 {
        m.clear();
        let pair = r.n(2) == 0;
        let count = 2 + r.n(6) as usize;
        let cases: Vec<u32> = (0..count)
            .map(|_| tag_pattern(&mut m, &mut r, pair, 0))
            .collect();
        let guard: Vec<bool> = (0..count).map(|_| r.n(5) == 0).collect();
        absent += u32::from(m.nodes.iter().any(|node| node.flags & ABSENT != 0));
        m.find_empty();
        m.classify(&cases, |case| !guard[case]);
        for case in 0..count {
            let [mut rows, mut each] = [vec![], vec![]];
            m.minimal_before(&mut Tags, &cases, case, &mut rows);
            m.minimal_before_each(&mut Tags, &cases, case, &mut each);
            let [mut said, mut wanted] = [vec![], vec![]];
            m.unused(&mut Tags, &rows, cases[case], &mut said);
            m.unused(&mut Tags, &each, cases[case], &mut wanted);
            assert_eq!(said, wanted, "round {round} case {case}: what is said");
            assert_eq!(rows, each, "round {round} case {case}: the cases before");
            unused += u32::from(!said.is_empty());
            dropped += u32::from(rows.len() < (0..case).filter(|&at| !guard[at]).count());
        }
    }
    assert!(
        absent > 10_000 && unused > 5_000 && dropped > 5_000,
        "{absent} {unused} {dropped}"
    );
}

/// The steps of both checks of the cases `make` makes; those that `guarded` names
/// have a guard.
fn steps_of(
    size: u32,
    make: impl Fn(&mut Matrix, u32) -> Vec<u32>,
    guarded: impl Fn(u32, u32) -> bool,
) -> u64 {
    let mut m = Matrix::default();
    m.clear();
    let cases = make(&mut m, size);
    let mut types = Wide(size + 1);
    steps::scope(|| {
        m.classify(&cases, |case| !guarded(size, case as u32));
        let mut rows = Vec::new();
        m.minimal(&mut types, &cases, &mut rows);
        // Of 1,000 questions and more OCaml leaves some, so either answer.
        m.exhaust(&mut types, &rows, NONE);
        for case in 0..cases.len() {
            rows.clear();
            m.minimal_before(&mut types, &cases, case, &mut rows);
            let mut verdicts = Vec::new();
            m.unused(&mut types, &rows, cases[case], &mut verdicts);
            assert!(verdicts.is_empty());
        }
    })
}

/// Ten times the input costs at most eleven times the steps, and no more than
/// `each` a unit of it.
fn linear(what: &str, each: u64, make: impl Fn(&mut Matrix, u32) -> Vec<u32>) {
    linear_guarded(what, each, make, |_, _| false);
}

fn linear_guarded(
    what: &str,
    each: u64,
    make: impl Fn(&mut Matrix, u32) -> Vec<u32>,
    guarded: impl Fn(u32, u32) -> bool + Copy,
) {
    let (small, large) = (
        steps_of(1_000, &make, guarded),
        steps_of(10_000, &make, guarded),
    );
    println!("{what}: {small} and {large}");
    assert!(large <= 11 * small, "{what}: {small} and {large}");
    assert!(small <= each * 1_000, "{what}: {small}");
}

fn constructor(m: &mut Matrix, place: u32, parts: &[u32]) -> u32 {
    node(m, Kind::Construct, place, 0, parts)
}

#[test]
fn cases_that_differ_are_not_compared() {
    linear("constructors", 60, |m, size| {
        (0..size).map(|at| constructor(m, at, &[])).collect()
    });
    linear("literals", 60, |m, size| {
        (0..size)
            .map(|at| node(m, Kind::String, at, NONE, &[]))
            .collect()
    });
    // `(A, 1), (A, 2), ..`: they differ in the second part.
    linear("one first head", 80, |m, size| {
        let first = constructor(m, 0, &[]);
        (0..size)
            .map(|at| {
                let second = node(m, Kind::String, at, NONE, &[]);
                node(m, Kind::Tuple, 2, NONE, &[first, second])
            })
            .collect()
    });
    // `Ok(X), Ok(Y), ..`.
    linear("one constructor", 80, |m, size| {
        (0..size)
            .map(|at| {
                let inner = constructor(m, at, &[]);
                node(m, Kind::Construct, 0, 1, &[inner])
            })
            .collect()
    });
    // A last `_` is compared with each.
    linear("wildcard last", 90, |m, size| {
        let mut cases: Vec<u32> = (0..size)
            .map(|at| node(m, Kind::String, at, NONE, &[]))
            .collect();
        cases.push(ANY);
        cases
    });
}

/// A case with a guard makes no later one unused (`do_rec`, 2485), so none is
/// compared with it, however many have one head.
#[test]
fn no_case_is_compared_with_a_guarded_one() {
    // `A(1) if .., A(2) if .., B2, A(4) if ..`: every third has no guard and a
    // constructor of its own.
    linear_guarded(
        "guarded, one constructor, and others",
        60,
        |m, size| {
            (0..size)
                .map(|at| match at % 3 {
                    2 => constructor(m, at, &[]),
                    _ => constructor(m, 0, &[]),
                })
                .collect()
        },
        |_, case| case % 3 != 2,
    );
    linear_guarded(
        "guarded, one constructor",
        60,
        |m, size| (0..size).map(|_| constructor(m, 0, &[])).collect(),
        |_, _| true,
    );
    // `A, _ if .., _ if .., B, C ..`: a wildcard is compared with the one case
    // before it that counts, not with those after it.
    linear_guarded(
        "guarded wildcards between",
        60,
        |m, size| {
            (0..size)
                .map(|at| match at {
                    _ if 0 < at && at < size / 2 => ANY,
                    _ => constructor(m, at, &[]),
                })
                .collect()
        },
        |size, case| 0 < case && case < size / 2,
    );
}

/// `(A, _), (_, A), (B, _), (_, B), ..`: every case is compatible with half of those
/// before it, so the pairs are the cost; which of them cover each other is asked once a
/// pair and not again for each case after them. Wrong body: `minimal_before_each`.
#[test]
fn wildcards_on_both_sides_cost_their_pairs() {
    let steps_at = |size| {
        steps_of(
            size,
            |m, size| {
                (0..size)
                    .map(|at| {
                        let head = constructor(m, at / 2, &[]);
                        let parts = if at % 2 == 0 { [head, ANY] } else { [ANY, head] };
                        node(m, Kind::Tuple, 2, NONE, &parts)
                    })
                    .collect()
            },
            |_, _| false,
        )
    };
    let (small, large) = (steps_at(100), steps_at(1_000));
    println!("wildcards on both sides: {small} and {large}");
    assert!(large <= 110 * small, "{small} and {large}");
    assert!(small <= 40 * 100 * 100, "{small}");
}

#[test]
fn size_and_depth_cost_a_step_each() {
    // Two cases that differ at the bottom, or in the last part: all of both
    // is looked at.
    linear("nested", 120, |m, size| {
        [0, 1]
            .map(|bottom| {
                let mut inner = constructor(m, bottom, &[]);
                for _ in 0..size {
                    inner = node(m, Kind::Construct, 1, 1, &[inner]);
                }
                inner
            })
            .to_vec()
    });
    linear("tuple", 120, |m, size| {
        [0, 1]
            .map(|last| {
                let mut parts = vec![constructor(m, 0, &[]); size as usize];
                parts[size as usize - 1] = constructor(m, last, &[]);
                node(m, Kind::Tuple, size, NONE, &parts)
            })
            .to_vec()
    });
}

#[test]
fn sizes() {
    assert_eq!(size_of::<Node>(), 24);
    assert_eq!(size_of::<Kind>(), 1);
    assert_eq!(size_of::<Tag>(), 8);
}
