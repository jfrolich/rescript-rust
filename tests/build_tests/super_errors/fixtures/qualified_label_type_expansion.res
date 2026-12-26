// The report expands the expected record type.
module N = {type t = {a: int}}
module Y = {type u = N.t}
module Z = {
  type r = {a: int}
  type s = {a: string}
}
let y: Y.u = {Z.a: 1}
