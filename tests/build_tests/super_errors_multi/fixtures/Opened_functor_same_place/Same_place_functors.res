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
