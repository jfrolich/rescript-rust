// The type of a module that applies a functor to a module beside it, compared
// with the module: both `F(E)` have the same path, and are of two functors.
open Mocha
open Test_utils

module type T = {
  type t
  let v: t
}

module E = {}

module W = {
  module F = (X: {}): T => {
    type t = int
    let v = 1
  }
  module A = F(E)
}

module type TW = module type of W

module Z: TW = W

// Through an alias, and in a functor over the module type.
module Alias = W
module Y: module type of Alias = Alias

module Over = (M: TW) => {
  let v = M.A.v
}
module O = Over(W)

describe(__MODULE__, () => {
  test("a functor application is kept with its functor", () => {
    eq(__LOC__, Obj.magic(Z.A.v), 1)
    eq(__LOC__, Obj.magic(Y.A.v), 1)
    eq(__LOC__, Obj.magic(O.v), 1)
  })
})
