// The match leaves conjunctive fields; the arrays resolve them to present through their links, which the coercion to a primitive does not follow.
let f = x => {
  let _ = switch x {
  | #a => 1
  | #b => 2
  }
  let _ = [x, #a]
  let _ = [x, #b]
  (x :> string)
}
