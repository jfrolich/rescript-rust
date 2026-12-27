// A private open row with an argument, in modules that are copied and aliased:
// the copy names the argument from where it stands, the source keeps its own.
open Mocha
open Test_utils

module M: {
  type t<'a> = private [> #a('a)]
  let mk: 'a => t<'a>
  let get: t<'a> => 'a
} = {
  type t<'a> = [#a('a) | #b]
  let mk = x => #a(x)
  let get = x =>
    switch x {
    | #a(x) => x
    | #b => assert(false)
    }
}

module N = {
  type u = A | B
  let w = (M.mk(B) :> [> #a(u)])
  module type T = module type of {
    let z = w
  }
  module Q = {
    let z = w
  }
  module R = Q
  let y = Q.z
  let good: M.t<u> = w
  let good2: M.t<u> = R.z
}

describe(__MODULE__, () => {
  test("the argument of a private row in a module that is copied", () => {
    eq(__LOC__, M.get(N.good), N.B)
    eq(__LOC__, M.get(N.good2), N.B)
  })
})
