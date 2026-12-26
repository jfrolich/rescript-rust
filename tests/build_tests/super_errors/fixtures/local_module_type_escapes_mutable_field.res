type box<'a> = {mutable c: 'a}
let f = b => {
  module L = {module type S = {let v: int}}
  module M = {let v = 1}
  b.c = module(M: L.S)
}
