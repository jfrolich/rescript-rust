module type S = {let v: int}
let f: unit => module(S) = () => {
  module L = {module type S = {let v: int}}
  module M = {let v = 1}
  module(M: L.S)
}
