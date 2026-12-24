// A GADT constructor below a tag refines types in its case: in a `switch`, an
// exception case, a `try`, a parameter and a `let`.
type rec t<_> = Int: t<int> | Str: t<string>
type rec e = E('b, 'b => int): e
exception R([#A | #B(e)])

let refines = (type a, x: [#A(t<a>) | #B], u: a): int =>
  switch x {
  | #A(Int) => u + 1
  | #A(Str) => 2
  | #B => 3
  }
let opens = (x: [#A(e) | #B]) =>
  switch x {
  | #A(E(v, g)) => g(v)
  | #B => 3
  }
let exceptionCase = f =>
  switch f() {
  | n => n
  | exception R(#B(E(v, h))) => h(v)
  }
let handler = f =>
  try f() catch {
  | R(#B(E(v, h))) => h(v)
  | _ => 0
  }
let parameter = (#A(E(v, g)): [#A(e)]) => g(v)
let binding = (x: [#A(e)]) => {
  let #A(E(v, g)) = x
  g(v)
}

// The type of the result is copied for each case that names a GADT
// constructor, so the equation of one does not reach the others.
let result = (type a, x: t<a>, u: a) =>
  switch x {
  | Str => 1
  | Int => u
  }
