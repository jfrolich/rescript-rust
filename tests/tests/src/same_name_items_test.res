open Mocha
open Test_utils

module A = Same_name_items

module Included = {
  include A.M
  let y: \"T" = x
  let u: T.t = s
  module Q: T = N
  let q: module(T) = pack
}
module Uses: Included.Uses = Included.Use

module Twice = {
  include A
  include M
  include H
  let l: Js.Js.t = Js.inner
  let k: Js.t = K
  let m: T.t = Al.v
}
module TwiceF = Twice.F(Twice.N)

module OfType: module type of A.M = A.M
module OfTypeF = OfType.F(OfType.T)
let named: (OfType.T.t, OfType.T.t) = OfTypeF.twice

// The signature names `Own` by the path of the module it is of.
module type FromAlias = module type of A.FromAlias
module type FromStructure = module type of A.FromStructure
module FromAlias: FromAlias = A.FromAlias
module FromStructure: FromStructure = A.FromStructure
let fromAlias: A.FromAlias.Again.r = FromAlias.Again.one
let fromStructure: A.FromStructure.Again.r = FromStructure.Again.one

module LocalAlias = {
  module M = A.FromStructure
  module type T = module type of M
  module K: T = A.FromStructure
  include A.FromStructure
  let one: K.Again.r = Again.one
}

describe(__MODULE__, () => {
  test("a type, a module type and a module of one name", () => {
    eq(__LOC__, (Included.y, Included.u, Uses.y), (4, "module", 4))
    eq(__LOC__, named, ("module", "module"))
    eq(__LOC__, Twice.m, "module")
  })

  test("a module inside one of its own name", () => {
    eq(__LOC__, (Twice.l, Twice.k), (A.H.Js.inner, A.H.k))
    let (a, b) = TwiceF.twice
    eq(__LOC__, a, b)
  })

  test("the module type of a module that applies a functor to its own item", () => {
    eq(__LOC__, (fromAlias.h, fromStructure.h, LocalAlias.one.h), (3, "own", "own"))
  })
})
