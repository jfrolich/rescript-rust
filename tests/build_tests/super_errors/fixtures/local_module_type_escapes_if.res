let f = b => {module L = {module type S = {let v: int}}
let g = (x: module(L.S)) => {module M = unpack(x)
M.v}
if b {g} else {g}}
