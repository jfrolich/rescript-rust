// The row of x stays open; only its row variable was linked to the closed row of y, which the coercion to a declared variant does not follow.
type t = | @as("a") A | @as("b") B
let f = (x, y: [#a | #b]) => {
  let _ = [x, #a]
  let _ = [x, y]
  (x :> t)
}
