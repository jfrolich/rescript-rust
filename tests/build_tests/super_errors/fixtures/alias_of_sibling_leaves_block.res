// `P` is named in `Q` by its identifier, and outside by its path.
module Q = {
  module P = {
    type t2 = D | E
    let v2 = D
  }
  module M3 = P
}
// Both name one type.
let same: Q.M3.t2 = Q.P.v2
let x = {
  module L = Q
  L.M3.v2
}
let _: unit = x
