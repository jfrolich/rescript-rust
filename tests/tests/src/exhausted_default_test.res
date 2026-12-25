// A case whose pattern covers every value of its type leaves nothing for the
// cases below it, also where the pattern is not a wildcard: the only
// constructor of a type, all constructors of one, the only tag of a closed row,
// and records and tuples of these. A failed match then goes past those cases.
@@warning("-8-11-12")

type one = One(int, int)
type three = A | B | C(int)
type rec witness<_> = Int: witness<int> | Str: witness<string>
type rec pair = Pair(witness<'a>, 'a): pair

exception Three(three)
exception Single(one)
exception Closed([#Only(int)])
exception Record({one: one, tag: [#Only]})
exception Typed(pair)
exception Number(int)

let single = (f, u, z) =>
  try f() catch {
  | Three(A) => u
  | Single(_) if z > 1 => 1
  | Single(One(_, _)) => 2
  }

let guarded = (f, u, z) =>
  switch f() {
  | n => n
  | exception Typed(Pair(Int, _)) => 7
  | exception Single(_) => u
  | exception Single(One(a, b)) if z > 1 => a + b
  }

let all = (f, u, z) =>
  try f() catch {
  | Single(One(1, _)) => u
  | Three(_) if z > 1 => 1
  | Three(A | B | C(_)) => 2
  }

let closed = (f, u, z) =>
  try f() catch {
  | Three(A) => u
  | Closed(_) if z > 1 => 1
  | Closed(#Only(_)) => 2
  }

let record = (f, u, z) =>
  try f() catch {
  | Three(A) => u
  | Record(_) if z > 1 => 1
  | Record({one: One(_, _), tag: #Only}) => 2
  }

// Not covered: a constant below the only constructor.
let number = (f, u, z) =>
  try f() catch {
  | Three(A) => u
  | Single(_) if z > 1 => 1
  | Single(One(3, _)) => 2
  | Number(_) => 3
  }

let run = f =>
  try f() catch {
  | _ => -1
  }

let raising = (e, ()) => throw(e)

Mocha.describe("exhausted_default_test", () => {
  let eq = (a, b) => Test_utils.eq(__LOC__, a, b)
  let exns = [
    Three(A),
    Three(C(1)),
    Single(One(1, 2)),
    Single(One(3, 4)),
    Closed(#Only(1)),
    Record({one: One(1, 2), tag: #Only}),
    Typed(Pair(Int, 7)),
    Typed(Pair(Str, "x")),
    Number(1),
  ]
  let all_of = (m, z) => exns->Array.map(e => run(() => m(raising(e, _), 9, z)))

  Mocha.test("the only constructor", () => {
    eq(all_of(single, 0), [9, -1, 2, 2, -1, -1, -1, -1, -1])
    eq(all_of(single, 2), [9, -1, 1, 1, -1, -1, -1, -1, -1])
    eq(all_of(guarded, 2), [-1, -1, 9, 9, -1, -1, 7, -1, -1])
  })
  Mocha.test("all constructors", () => {
    eq(all_of(all, 0), [2, 2, 9, -1, -1, -1, -1, -1, -1])
    eq(all_of(all, 2), [1, 1, 9, -1, -1, -1, -1, -1, -1])
  })
  Mocha.test("the only tag", () => {
    eq(all_of(closed, 0), [9, -1, -1, -1, 2, -1, -1, -1, -1])
    eq(all_of(record, 0), [9, -1, -1, -1, -1, 2, -1, -1, -1])
  })
  Mocha.test("a constant below", () => {
    eq(all_of(number, 0), [9, -1, -1, 2, -1, -1, -1, -1, 3])
  })
})
