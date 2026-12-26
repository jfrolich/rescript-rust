module type M = {type t = private int}
module F = (P: {let p: module(M)}) => {
  module R = unpack(P.p)
}
