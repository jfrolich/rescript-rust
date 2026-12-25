open Mocha
open Test_utils

type mid = Child_of_alias_and_top_module.Far.Mid.t
module Mid = Child_of_alias_and_top_module.Far.Mid

module type Holder = {
  module Q: module type of Mid
}

module Held: Holder = {
  module Q = Mid
}

module Replaced: Holder with module Q = Mid = {
  module Q = Mid
}

type twice = Child_of_alias_and_top_module.In.In.t
module Twice = Child_of_alias_and_top_module.In.In
module type OfTwice = module type of Twice

module Read = (P: OfTwice) => {
  let value = P.In.right
}

module Value = Read(Twice)

describe(__MODULE__, () => {
  test("a child named as a module of the unit", () =>
    eq(__LOC__, (Held.Q.In.right, Replaced.Q.In.right), (1, 1))
  )
  test("a child named as the module around it", () => eq(__LOC__, Value.value, 2))
})
