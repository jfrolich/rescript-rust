open Mocha
open Test_utils

module N = Module_lookup_order_target.N
module A = Module_lookup_order.TypeFirst
module B = Module_lookup_order.ValueFirst
module C = Module_lookup_order.FunctorFirst

describe(__MODULE__, () => {
  test("a type has one identity, whatever was read first", () => {
    let one: A.Y.Mid.In.t = A.c(N.make(1))
    let two: B.Y.Al.Q.R.In.t = B.c(one)
    let three: C.Z.Q.R.In.t = C.c(two)
    eq(__LOC__, (one.d, two.d, three.d), (1, 1, 1))
  })

  test("the modules of both orders have each other's module type", () => {
    module U: A.S = B.Y
    module V: B.S = A.Y
    let u: U.Mid.In.t = V.Al.Q.R.In.make(2)
    eq(__LOC__, u.d, 2)
  })
})
