// `p` is an `int`, not a `num`: each case has a type of its own.
type num = int
let f = (p, q: num, c) =>
  for _ in switch c {
  | 1 => q
  | _ => p
  } to 3 {
    ()
  }
let wrong: string = f
