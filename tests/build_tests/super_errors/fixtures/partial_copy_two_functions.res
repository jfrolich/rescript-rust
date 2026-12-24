// Two functions over one `x` cannot give the argument of `#C` two types. The
// type of `y` makes each match copy the type of `(x, y)` in part.
let f = (x, y: [< #C | #D]) => {
  let _ = switch x {
  | #C(_) => 1
  | #D => 2
  | _ => 3
  }
  let g = () =>
    switch (x, y) {
    | (#C(1), #D) => 1
    | _ => 2
    }
  let h = () =>
    switch (x, y) {
    | (#C("s"), #D) => 1
    | _ => 2
    }
  (g, h)
}
