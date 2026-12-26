open Mocha
open Test_utils

module Lib = Functor_type_by_name

module type Again = {
  module Make: Lib.T
}

module Three = Lib.Make(Lib.Arg)

module Used = Lib.Use({
  module Make = Lib.Make
})

module Curried = Lib.UseCurried((A: {type t}) => Lib.Make)

describe(__MODULE__, () => {
  test("a functor type by name", () => {
    eq(__LOC__, Lib.both, 2)
    eq(__LOC__, Lib.toInt(Three.v), 1)
    eq(__LOC__, Used.v, 1)
    eq(__LOC__, Used.args->Array.length, 0)
    eq(__LOC__, Curried.v, 1)
    eq(__LOC__, Lib.inner, 3)
  })
})
