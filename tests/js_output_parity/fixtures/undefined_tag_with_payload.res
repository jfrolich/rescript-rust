// A constructor with a payload whose tag is `undefined`: OCaml keeps an option
// of its type wrapped.
type tagged = A(int, int) | @as(undefined) B(int)
@unboxed type direct = C(array<int>) | @as(undefined) D(bool)

let someTagged = (a: tagged) => Some(a)
let someDirect = (a: direct) => Some(a)
let read = (x: option<tagged>) =>
  switch x {
  | None => 0
  | Some(A(_)) => 1
  | Some(B(_)) => 2
  }
