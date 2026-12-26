module type M = {exception X({a: int})}
module F = (P: {let p: module(M)}) => {
  module R = unpack(P.p)
}
