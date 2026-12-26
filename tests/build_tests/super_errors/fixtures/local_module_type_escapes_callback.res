let f = (type a, v: a) => {
  module L = {module type S = {let v: a}}
  let mk = () => {module M = {let v = v}
module(M: L.S)}
  let get = (x: module(L.S)): a => {module M = unpack(x)
M.v}
  let use = (h) => h(mk())
use
}
let u = f(1)
