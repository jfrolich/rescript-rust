let f = (type a, v: a) => {
  module L = {module type S = {let v: a}}
  let mk = () => {module M = {let v = v}
module(M: L.S)}
  let get = (x: module(L.S)): a => {module M = unpack(x)
M.v}
  n => n > 0 ? Ok(mk()) : Error(get)
}
let mk = () => switch f(1)(1) {| Ok(x) => x | Error(_) => assert(false)}
let get = switch f("a")(0) {| Error(g) => g | Ok(_) => assert(false)}
let s: string = get(mk())
Console.log(s->String.length)
