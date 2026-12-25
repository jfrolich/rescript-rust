// An upper bound from an annotation, its fields resolved to present by unification.
let f = (x: [< #a | #b]) => {
  let _ = [x, #a]
  let _ = [x, #b]
  (x :> string)
}
