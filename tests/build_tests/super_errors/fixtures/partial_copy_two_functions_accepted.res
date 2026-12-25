// partial_copy_two_functions.res with one type for the argument of `#C`, and
// a tag that one function alone names.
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
    | (#C(2), #D) => 1
    | (#E("s"), _) => 2
    | _ => 3
    }
  (g, h)
}
let _ = f(#C(3), #D)
let _ = f(#E("t"), #C)
