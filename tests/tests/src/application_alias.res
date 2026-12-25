// The components of a module that is an alias inside the result of a functor
// application (`Id2(X).Y`): the functor and the argument are both items of
// this unit. The units application_alias_second, application_alias_same_place
// and application_alias_test read them.
module type S = {
  module I: {
    type s
    type c = {k: s}
    let v: s
    let c: c
  }
}
module Id2 = (Z: S) => {
  module Y = Z
  include Y
}
module X = {
  module I = {
    type s = int
    type c = {k: s}
    let v = 3
    let c = {k: 4}
  }
}
module G = (P: S) => {
  type q = Q(P.I.s)
  let q = Q(P.I.v)
}
module Id = (Z: S) => {
  include Z
}
module F = (Z: S) => {
  module A0 = Id2(Z)
  module A1 = A0
  module A2: S = A0
  module N = G({include Id(A2)})
}
module M = F(X)
