module N = {type t = {a: int}}
module Y = {type u = N.t}
module Z = {type r = {a: int}}
let f = (x: Y.u) =>
  switch x {
  | {Z.a: 1} => 1
  | _ => 2
  }
