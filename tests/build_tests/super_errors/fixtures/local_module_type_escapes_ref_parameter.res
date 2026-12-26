let f = r => {
  module L = {module type S = {let v: int}}
  module M = {let v = 1}
  r := Some(module(M: L.S))
}
