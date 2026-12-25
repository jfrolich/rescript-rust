open Opened_functor

module X = {
  type s = int
  let v = 3
}
module M = F(X)
module N = G(X)
let sameHere = (x: M.Again.r): N.r => x

module I = Included(X)
module C1 = Curried(X)
module C = C1(X)
module O = OfOwn(X)
module Incl = {
  include F(X)
}
module Typed: module type of F = F
module T = Typed(X)
module type Functor = module type of F
module Apply = (Z: Functor) => {
  module R = Z(X)
}
module Applied = Apply(F)
module Unnamed = F({
  type s = int
  let v = 5
})
let inFunction = () => {
  module Local = F(X)
  Local.one.h
}
