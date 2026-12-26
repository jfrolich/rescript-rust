open Mocha
open Test_utils

// The same module types through their unit's interface.
module One = Modtype_name_bound_again.M.F(Modtype_name_bound_again.Outer)

module Again = {
  include Modtype_name_bound_again.M
  module Two = N.F({
    module S = Modtype_name_bound_again.Outer
  })
}

module Pair = {
  include Modtype_name_bound_again.Pair
}

module type Holder = {module N: Modtype_name_bound_again.Pair.S}

let read = (holder: module(Holder with type N.I.t = int)) => {
  module H = unpack(holder)
  H.N.I.v + 1
}

module Open = Modtype_name_bound_again.Open({
  module type Q = {
    let u: int
  }
  module Q = {
    let v = 6
  }
  module N = {
    let u = 7
  }
})

describe(__MODULE__, () => {
  test("a module type bound again further in", () => {
    eq(__LOC__, Modtype_name_bound_again.One.v, 41)
    eq(__LOC__, Modtype_name_bound_again.Two.v, 42)
    eq(__LOC__, One.v, 41)
    eq(__LOC__, Again.Two.v, 42)
  })
  test("a module type with the name of a module", () => {
    module Three = {
      module N = {
        module I = {
          type t = int
          let v = 3
        }
      }
    }
    eq(__LOC__, read(module(Three)), 4)
  })
  test("a module with an abstract module type", () => {
    eq(__LOC__, Open.w, 5)
    eq(__LOC__, Open.N.u, 7)
  })
})
