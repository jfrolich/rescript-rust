// `N` has its module type by name, and there is no module of that name.
module type S = {
  type t
  let v: t
}
module type P = {
  module N: S
}
let increment = (x: module(P with type N.t = int)) => {
  module M = unpack(x)
  M.N.v + 1
}
