// The variable of a removed field takes the place of the read and of its
// location; what stands around it keeps its own.
type r = {a: int, b: int, c: int}
type rest = {c: int}
@val external ext: (int, int) => int = "ext"
@val external use: 'a => unit = "use"

let reads = (s: r, k) => {
  let {a: _, b: _, ...rest as rest} = s
  let x = s.a
  if k {
    use(ext(s.a, x))
  }
  for i in 0 to s.b {
    use(ext(i, s.a))
  }
  switch s.b {
  | 1 => use(s.a)
  | 2 => use(ext(s.a, 2))
  | _ => ()
  }
  use(y => ext(y, s.b))
  (rest, x, s.a + s.b)
}
let returned = (s: r) => {
  use(s.a)
  let {a: _, b: _, ...rest as rest} = s
  rest
}
