let f = () => {module L = {module type S = {let v: int}}
(x: module(L.S)) => {module M = unpack(x)
M.v}}
let g = f()
