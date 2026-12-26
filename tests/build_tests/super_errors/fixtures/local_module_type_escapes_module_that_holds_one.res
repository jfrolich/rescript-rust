let f = () => {
  module L = {module type S = {let v: int}
module type H = {let s: module(S)}}
  module M = {let v = 1}
  module N = {let s = module(M: L.S)}
  module(N: L.H)
}
