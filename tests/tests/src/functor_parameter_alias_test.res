open Mocha
open Test_utils

module A = Functor_parameter_alias
module M = A.F(A.XK)

describe(__MODULE__, () => {
  test("a functor's parameter and its alias have the same types", () => {
    let tv: string = M.d
    let byAlias: M.A1.Q.r = M.c
    let byArgument: A.X.r = byAlias
    eq(__LOC__, tv, "tv")
    eq(__LOC__, byAlias.f, "x")
    eq(__LOC__, byArgument.g, A.X.I.W)
    eq(__LOC__, M.l, ["tv", "tv", "tv", "x"])
  })
})
