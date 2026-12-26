let f = () => {module L = {module type S = {let v: int}}
let g = (x: module(L.S), y: int) => {module M = unpack(x)
M.v + y}
let h = z => g(z, ...)
h}
