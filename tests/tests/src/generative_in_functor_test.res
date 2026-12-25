open Mocha
open Test_utils

module G = Generative_in_functor

describe("Generative_in_functor", () => {
  test("a functor makes types in an expression and in a generative functor", () => {
    eq(__LOC__, (G.One.read(), G.TwoK.n, G.ThreeK.n), (1, 2, 3))
  })
})
