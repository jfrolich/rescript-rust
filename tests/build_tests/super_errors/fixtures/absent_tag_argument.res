// absent_tag.res for a tag with an argument, below a parameter's pattern.
let f = (x: [< #A(int) | #B]) => {
  let _ = switch x {
  | #A(_) => 0
  | _ => 9
  }
  let _ = switch x {
  | #C(1) => 0
  }
  x
}
