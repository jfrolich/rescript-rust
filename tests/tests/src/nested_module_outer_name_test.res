open Mocha
open Test_utils

// A local nested module that names an item two or more modules further out:
// an alias, a type, an exception and a module type.
module Al = {
  let v = "outer"
  let k = 1
}
type t = T(int)
exception Failed(int)
module Sub = {
  let v = "sub"
  type w = Q(int)
  module type Holder = {
    let x: t
    let w: w
    module Held = Al
  }
  module X = {
    module Al = Al
    module W = {
      module Sub = Al
      let q = Q(3)
      exception Again = Failed
      module Deep = {
        module Outer = Al
      }
    }
  }
}

// The names of a module type are those of the module that has it.
module type S = {
  type w = Q(int)
  module X: {
    let q: w
    module Y: {
      let z: w
    }
  }
}
module M: S = {
  type w = Q(int)
  module X = {
    let q = Q(1)
    module Y = {
      let z = Q(8)
    }
  }
}
let same = M.X.Y.z == M.Q(8)

module After = {
  module Al = {
    let v = "wrong"
    let k = 0
  }
  let v = Sub.X.W.Sub.v
  let k = Sub.X.W.Deep.Outer.k
  module Held: Sub.Holder = {
    let x = T(1)
    let w = Sub.Q(2)
    module Held = Sub.X.Al
  }
}

describe(__MODULE__, () => {
  test("a value", () => {
    eq(__LOC__, After.v, "outer")
    eq(__LOC__, After.k, 1)
    eq(__LOC__, After.Held.Held.v, "outer")
  })
  test("a type", () => {
    eq(__LOC__, same, true)
    eq(__LOC__, Sub.X.W.q, Sub.Q(3))
  })
  test("an exception", () => {
    let caught = try throw(Sub.X.W.Again(4)) catch {
    | Failed(n) => n
    }
    eq(__LOC__, caught, 4)
  })
})
