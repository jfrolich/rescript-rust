// The match leaves conjunctive fields that the arrays resolve to present; coercing to a declared variant reads them as the row holds them.
type t = | @as("a") A | @as("b") B
let f = x => {
  let _ = switch x {
  | #a => 1
  | #b => 2
  }
  let _ = [x, #a]
  let _ = [x, #b]
  (x :> t)
}
