// partial_copy_row_variable.res with the argument the matches ask for.
let f = (x, y: [< #A | #B]) => {
  let _ = switch x {
  | #A(_) => 1
  | #B => 2
  | _ => 3
  }
  let g = () =>
    switch (x, y) {
    | (#A(n), #A) => n + 1
    | (#A(_), _) => 1
    | _ => 2
    }
  (g, x)
}
let (g, _) = f(#A(1), #A)
let _: int = g()
