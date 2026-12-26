open Mocha
open Test_utils

module Lib = Functor_type_named_in_functor

module Applied = Lib.H()
module One = Applied.Make(Lib.Arg)
module Two = Applied.Make(Lib.Arg)

describe(__MODULE__, () => {
  test("a functor type named inside a functor", () => {
    eq(__LOC__, Lib.same(Lib.Two.made), 1)
    eq(__LOC__, Lib.Shadowed.made, 1)
    eq(__LOC__, Lib.Three.Sub.i :> array<string>, ["a"])
  })

  test("the same from another file", () => {
    let same = (x: One.u) => (x :> int)
    eq(__LOC__, same(Two.made), 1)
    eq(__LOC__, Two.Sub.i :> array<string>, ["a"])
  })
})
