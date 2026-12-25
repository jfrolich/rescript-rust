// In `F`, `P.K` and its alias `A1.Q` are one module: a type of one is the type
// of the other, also in what a functor applied to the alias gives.
module type S = {
  module I: {
    type s
    type v = V(s) | W
    let v: s
  }
  type top = I.s
  type r = {f: I.s, g: I.v}
  let tv: top
}
module X = {
  module I = {
    type s = string
    type v = V(s) | W
    let v = "x"
  }
  type top = I.s
  type r = {f: I.s, g: I.v}
  let tv = "tv"
}
module Id = (Z: S) => {
  let t: Z.top = Z.I.v
  let r: Z.r = {f: Z.tv, g: Z.I.V(Z.tv)}
}
module F = (P: {module K: S}) => {
  module A1 = {
    module Q = P.K
  }
  let a: A1.Q.top = P.K.tv
  let b: P.K.I.s = A1.Q.tv
  let c: A1.Q.r = ({f: P.K.I.v, g: P.K.I.W}: P.K.r)
  let d = switch A1.Q.I.V(P.K.tv) { | P.K.I.V(s) => (s: P.K.top) | P.K.I.W => a }
  module N = Id(A1.Q)
  module N2 = Id({include A1.Q})
  let e: P.K.r = N.r
  let l = [a, b, d, N.t]
}
module XK = {
  module K = X
}
