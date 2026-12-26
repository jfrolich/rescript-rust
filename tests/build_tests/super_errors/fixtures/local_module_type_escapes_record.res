type r<'a, 'b> = {mk: 'a, get: 'b}
let f = (type a, v: a) => {
  module L = {module type S = {let v: a}}
  let mk = () => {module M = {let v = v}
module(M: L.S)}
  let get = (x: module(L.S)): a => {module M = unpack(x)
M.v}
  {mk, get}
}
let mk = f(1).mk
let get = f("a").get
let s: string = get(mk())
Console.log(s->String.length)
