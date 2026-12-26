let f = b => switch b {
| true => {module L = {module type S = {let v: int}}
(x: module(L.S)) => {module M = unpack(x)
M.v}}
| false => assert(false)
}
