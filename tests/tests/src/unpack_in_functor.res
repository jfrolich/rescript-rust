// A functor may unpack a module that declares no type of its own, also when
// its module type is named through another module.

module T = Unpack_in_functor_modtypes

module Far = (P: {let p: module(T.V)}) => {
  module R = unpack(P.p)
}

module FarName = (P: {let p: module(T.Again)}) => {
  module R = unpack(P.p)
}

module FarEquation = (P: {let p: module(T.Equation)}) => {
  module R = unpack(P.p)
}

module FarNested = (P: {let p: module(T.Nested)}) => {
  module R = unpack(P.p)
}

module FarFunctor = (P: {let p: module(T.Functor)}) => {
  module R = unpack(P.p)
}

module Near = {
  module type V = {let v: int}
  module type Again = V
}

module NearName = (P: {let p: module(Near.Again)}) => {
  module R = unpack(P.p)
}

module A = Far({
  let p = module(T.One: T.V)
})
module B = FarName({
  let p = module(T.One: T.Again)
})
module C = FarEquation({
  let p = module(
    {
      type t = int
      let v = 3
    }: T.Equation
  )
})
module D = FarNested({
  let p = module({module S = T.One}: T.Nested)
})
module E = FarFunctor({
  let p = module(
    (P: T.V) => {
      let v = P.v + 4
    }: T.Functor
  )
})
module F = NearName({
  let p = module(T.One: Near.Again)
})
module Applied = E.R(T.One)

// An expression in a functor is not its body: it may unpack a module that
// has types of its own.
module InExpression = (P: {let p: module(T.Abstract)}) => {
  let read = () => {
    module R = unpack(P.p)
    R.v
  }
  let packed = module(unpack(P.p): T.Abstract)
}

module G = InExpression({
  let p = module(
    {
      type t = int
      let v = 5
    }: T.Abstract
  )
})
