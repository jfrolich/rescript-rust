open Mocha
open Test_utils

module G = Generative_in_functor

describe("Generative_in_functor", () => {
  test("a functor makes types in an expression, a generative functor and a type of a module", () => {
    eq(__LOC__, (G.One.read(), G.TwoK.n, G.ThreeK.n, G.Four.n), (1, 2, 3, 4))
  })
})
