// The numeric form: conjunctive fields resolved to present do not coerce to int.
let f = x => {
  let _ = switch x {
  | #1 => 1
  | #2 => 2
  }
  let _ = [x, #1]
  let _ = [x, #2]
  (x :> int)
}
