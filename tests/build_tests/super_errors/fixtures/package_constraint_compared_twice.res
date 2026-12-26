// The first of the two comparisons ends the check: the warning before it is
// reported, the one after it is not.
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
let before = (x: option<int>) =>
  switch x {
  | Some(_) => 1
  }
let first = (type a, x: kind<a>, y: kind<a>) =>
  switch (x, y) {
  | (One, One) => 1
  | (Two, Two) => 2
  }
let second = (type a, x: kind<a>, y: kind<a>) =>
  switch (x, y) {
  | (One, One) => 1
  | (Two, Two) => 2
  }
let after = (x: option<int>) =>
  switch x {
  | Some(_) => 1
  }
