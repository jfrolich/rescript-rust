// The two matches on `x` refine one value: `#A` cannot have an int argument
// in the second and a string argument at the call.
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
let r = f(#A("s"), #A)
