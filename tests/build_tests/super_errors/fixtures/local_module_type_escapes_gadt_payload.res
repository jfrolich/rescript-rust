type rec k<_> = Int: k<int> | Any('a): k<'a>
let f = () => {
  module L = {module type S = {let v: int}}
  module M = {let v = 1}
  Any(module(M: L.S))
}
