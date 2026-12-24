// A declaration nothing reads any more, in a function that stands in a test, a
// scrutinee, a bound or an iterable.
@val external ext: 'a => 'b = "ext"
@val external make: unit => int = "make"
let inTest = a =>
  if ext(() => {
    let t = (a, make())
    let (p, q) = t
    ext(p)
    ext(q)
  }) {
    1
  } else {
    2
  }
let inSwitch = a =>
  switch ext(() => {
    let t = (a, make())
    let (p, q) = t
    ext(p)
    ext(q)
  }) {
  | 0 => ext(1)
  | 1 => ext(2)
  | 2 => ext(3)
  | _ => ext(4)
  }
let inString = a =>
  switch ext(() => {
    let t = (a, make())
    let (p, q) = t
    ext(p)
    ext(q)
  }) {
  | "a" => ext(1)
  | "b" => ext(2)
  | "c" => ext(3)
  | _ => ext(4)
  }
let inLoops = a => {
  for i in ext(() => { let t = (a, make()); let (p, q) = t; ext(p); ext(q) }) to ext(() => { let t = (a, make()); let (p, q) = t; ext(p); ext(q) }) {
    ext(i)
  }
  while ext(() => { let t = (a, make()); let (p, q) = t; ext(p); ext(q) }) {
    ext(1)
  }
}
let inIterable = a => {
  for x of ext(() => { let t = (a, make()); let (p, q) = t; ext(p); ext(q) }) {
    ext(x)
  }
}
