open Mocha
open Test_utils

module U = Unpack_in_functor

describe("Unpack_in_functor", () => {
  test("a functor unpacks a module without a type of its own", () => {
    eq(__LOC__, (U.A.R.v, U.B.R.v, U.C.R.v, U.D.R.S.v, U.Applied.v, U.F.R.v), (1, 1, 3, 1, 5, 1))
  })

  test("an expression in a functor unpacks a module with a type of its own", () => {
    module R = unpack(U.G.packed)
    eq(__LOC__, (U.G.read(), R.v), (5, 5))
  })
})
