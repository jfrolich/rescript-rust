// The first match leaves `x` at most `#A | #B`, so the second one names a tag
// `x` cannot have. Its type is read when the whole file is typed.
let f = (x: [< #A | #B]) => {
  let _ = switch x {
  | #A => 0
  | _ => 9
  }
  let _ = switch x {
  | #C => 0
  }
  x
}
