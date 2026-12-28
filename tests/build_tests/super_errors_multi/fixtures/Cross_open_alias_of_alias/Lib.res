module M = {
  type o = O
  module I = {
    type t<'a> = {x: 'a, o: o}
    let v = {x: 1, o: O}
    let f = (k: t<'a>) => k
  }
}
module A = M.I
module B = A
module W = {
  module C = B
}
