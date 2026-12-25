module G = (P: {module I: {type t; type d = V(t) | W; let v: d}}) => {
  let r = P.I.v
}
module F = (P: {module I: {type t; type d = V(t) | W; let v: d}}) => {
  include G({include P})
  module Again = G(P)
}
module M = F({
  module I = {
    type t = float
    type d = V(t) | W
    let v = V(1.5)
  }
})
let r = M.r
let same = M.r == M.Again.r
