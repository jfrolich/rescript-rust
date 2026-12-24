// A function literal that stands twice in the output: the right side of `&&`
// is repeated when both tests on its left can be simplified with it. In the
// copy, `f` reads `p` above the declaration of `p`.
external typeof: 'a => string = "%typeof"
external identity: 'a => 'b = "%identity"
type pair = {a: unit => int, b: unit => int}

let functions = (x: string) => [
  typeof(x) === "string" &&
  x !== "t" &&
  (x === "s" ||
    identity(n => {
      let rec f = () => p.a() + 1
      and p = {a: () => n, b: () => f()}
      f() + p.b()
    })),
]
let copied = (x: string) => [
  typeof(x) === "string" &&
  x !== "t" &&
  (x === "s" &&
    identity(n => {
      let rec f = () => p.a() + 1
      and p = {a: () => n, b: () => f()}
      f() + p.b()
    })),
]
let call = (x, n) => {
  let f: int => int = identity(copied(x)->Array.getUnsafe(0))
  f(n)
}
let called = (x, n) => {
  let f: int => int = identity(functions(x)->Array.getUnsafe(0))
  f(n)
}
