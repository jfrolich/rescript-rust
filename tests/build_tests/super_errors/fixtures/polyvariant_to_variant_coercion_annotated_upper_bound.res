// An annotated upper bound whose fields unification resolved to present does not coerce to a declared variant.
type t = | @as("a") A | @as("b") B
let f = (x: [< #a | #b]) => {
  let _ = [x, #a]
  let _ = [x, #b]
  (x :> t)
}
