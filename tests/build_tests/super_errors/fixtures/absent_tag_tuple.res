// absent_tag.res inside a tuple: the error is at the tag, not at the pattern.
let f = (x: [< #A | #B], y: int) => {
  let _ = switch x {
  | #A => 0
  | _ => 9
  }
  let _ = switch (y, x) {
  | (1, #C) => 0
  | (_, #D) => 1
  }
  x
}
