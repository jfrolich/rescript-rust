// The pattern `D(n)` uses the constructor, not the module `D`. Only `M` is
// shadowed and used.
@@warning("+44")
module A = {
  module M = {
    let one = 1
  }
  module D = {
    let v = 1
  }
}
module B = {
  module M = {
    type t = D(int) | E
  }
  module D = {
    let v = 2
  }
}
open A
open B
let read = (x: M.t) =>
  switch x {
  | D(n) => n
  | E => 0
  }
