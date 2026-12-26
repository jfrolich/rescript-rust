let f = () => {module L = {module type S = {let v: int}}
let g = (x: option<module(L.S)>) => 1
g}
