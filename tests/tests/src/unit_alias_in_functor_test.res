open Mocha
open Test_utils

module A = Unit_alias_target
module B = Unit_alias_in_functor

module type Of_sub = module type of B.Sub
module Sub: Of_sub = B.Sub

module type Of_deep = module type of B.Deep2
module Deep: Of_deep = B.Deep2

module Take = (X: module type of B.Sub) => {
  let wrap = (x: X.M.t): X.Al.In.wrapped => {inside: x}
  let same = (x: A.t): X.Again.t => x
}
module Taken = Take(B.Sub)

module type Holds = {
  module Q: {
    let v: int
  }
}
module Replaced: Holds with module Q = B.Sub = {
  module Q = B.Sub
}

describe(__MODULE__, () => {
  test("a type keeps its unit through an alias in a functor's result", () => {
    let one: Sub.M.t = A.Named("one")
    let two: Sub.Al.In.t = one
    eq(__LOC__, A.show(two), "one")
    eq(__LOC__, A.show(B.here), "here")
    eq(__LOC__, Taken.wrap(A.Named("two")), {A.inside: Taken.same(A.Named("two"))})
  })

  test("the same deeper, and after `with module`", () => {
    let one: Deep.Deep1.M.t = A.Named("deep")
    let two: Deep.M.t = one
    eq(__LOC__, A.show((two: Deep.Deep1.Sub.Again.t)), "deep")
    let three: Replaced.Q.M.t = A.Named("replaced")
    eq(__LOC__, A.show(three), "replaced")
  })
})
