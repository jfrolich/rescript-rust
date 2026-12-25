module type V = {let v: int}
module type M = {module type U = V}
module F = (P: {let p: module(M)}) => {
  module R = unpack(P.p)
}
