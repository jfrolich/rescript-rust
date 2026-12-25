// Equal arms of inline records whose type is in another unit.
open Mocha
open Test_utils

module Lib = Inline_record_equal_arms_lib

let id = (x: Lib.t) =>
  switch x {
  | Aa({id}) => `t-${id}`
  | Bb({id}) => `t-${id}`
  | Cc({id}) => `t-${id}`
  | N(_) => ""
  }

let bump = (x: Lib.cell) =>
  switch x {
  | K(r) => {
      r.n = r.n + 1
      r.n
    }
  | L(r) => {
      r.n = r.n + 1
      r.n
    }
  | O(n) => n
  }

describe(__MODULE__, () => {
  test("reads", () => {
    eq(__LOC__, "t-a", id(Aa({s: "s", id: "a", z0: "z0", z1: "z1", z2: "z2", z3: "z3", z4: "z4", z5: "z5", z6: "z6", z7: "z7"})))
    eq(__LOC__, "t-b", id(Bb({s: "s", id: "b"})))
    eq(__LOC__, "t-c", id(Cc({s: "s", id: "c", z0: "z0", z1: "z1", z2: "z2", z3: "z3", z4: "z4", z5: "z5", z6: "z6", z7: "z7", z8: "z8", z9: "z9"})))
    eq(__LOC__, "", id(N(1)))
  })
  test("writes", () => {
    let k = Lib.K({n: 1, z0: "z0", z1: "z1", z2: "z2", z3: "z3", z4: "z4", z5: "z5", z6: "z6", z7: "z7", z8: "z8", z9: "z9"})
    let l = Lib.L({n: 5, z0: "z0", z1: "z1", z2: "z2", z3: "z3", z4: "z4", z5: "z5", z6: "z6", z7: "z7", z8: "z8", z9: "z9", z10: "z10"})
    eq(__LOC__, (2, 3), (bump(k), bump(k)))
    eq(__LOC__, (6, 7), (bump(l), bump(l)))
    eq(__LOC__, 9, bump(O(9)))
  })
})
