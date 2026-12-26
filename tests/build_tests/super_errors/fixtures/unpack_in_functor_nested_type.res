module M = {
  module type T = {type t}
  module type Nested = {module S: T}
}
module F = (P: {let p: module(M.Nested)}) => {
  module R = unpack(P.p)
}
