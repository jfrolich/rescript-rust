// The results of these functors name functors and modules of this unit.
// opened_functor_user applies them through an `open`, where they are
// `Opened_functor.G(X)` as anywhere else; opened_functor_test reads that.
module type S = {
  type s
  let v: s
}
module G = (P: S) => {
  type r = {h: P.s}
  let mk = (h: P.s): r => {h: h}
}
module F = (P: S) => {
  module Again = G(P)
  let one = Again.mk(P.v)
}
module Included = (P: S) => {
  include G(P)
  let one = mk(P.v)
}
module Curried = (P: S, Q: S) => {
  module Again = G(P)
  module Other = G(Q)
  let one = Again.mk(P.v)
}
module Own = {
  type s = string
  let v = "own"
}
module OfOwn = (_: S) => {
  module In = (Q: S) => {
    module Again = G(Q)
    let one = Again.mk(Q.v)
  }
  include In(Own)
  module Named = In(Own)
}
