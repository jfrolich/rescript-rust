// The same constraint, met while two package types are compared: there is no
// single place for the error.
module type P1 = {
  module type R = {
    type t
  }
  module Q: R
}
module type P2 = {
  module type R = {
    type t
  }
  module Q: R
}
type rec kind<_> =
  | One: kind<module(P1 with type Q.t = int)>
  | Two: kind<module(P2 with type Q.t = int)>
let f = (type a, x: kind<a>, y: kind<a>) =>
  switch (x, y) {
  | (One, One) => 1
  | (Two, Two) => 2
  }
