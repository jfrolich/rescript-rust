module type M = {module G: (X: {}) => {type t}}
module F = (P: {let p: module(M)}) => {
  module R = unpack(P.p)
}
