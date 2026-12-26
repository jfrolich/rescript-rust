module type Box = {type t; let v: t}
let f = () => {
  module L = {module type S = {let v: int}}
  let g = (x: module(Box with type t = module(L.S))) => {module M = unpack(x)
ignore(M.v)}
  g
}
