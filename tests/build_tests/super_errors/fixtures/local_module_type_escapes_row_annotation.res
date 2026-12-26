let f = (x) => {
  let _: [> #a] = x
  module L = {module type S = {let v: int}}
  let _: [> #b(module(L.S))] = x
  x
}
