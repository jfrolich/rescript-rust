// One conjunctive field resolved to present: the row still holds it as conjunctive.
let f = x => {
  let _ = switch x {
  | #a => 1
  }
  let _ = [x, #a]
  (x :> string)
}
