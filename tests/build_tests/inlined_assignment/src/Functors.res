module type S = {let start: int; let step: (int, int) => int}
module type R = {let sum: (int, int) => int; let nested: int => int => int; let lazySum: (int, int, int => unit) => int}
// the assignment stands in functions of the functor's body
module Make = (X: S): R => {
  @inline
  let sum = (n, k) => {
    let s = ref(X.start)
    let old = s.contents
    for i in n to k { s := X.step(s.contents, i) }
    s.contents * 10 - old
  }
  let nested = n => m => {
    let s = ref(n)
    let old = s.contents
    for i in 0 to m { s := X.step(s.contents, i) }
    s.contents * 10 - old
  }
  @inline
  let lazySum = (n, k, f) => {
    let s = ref(n)
    f(s.contents)
    while s.contents < k { s := X.step(s.contents, 1) }
    f(s.contents)
    s.contents
  }
}
// the assignment runs when the functor is applied
module Eager = (X: S) => {
  let total = {
    let s = ref(X.start)
    let old = s.contents
    for i in 0 to 3 { s := X.step(s.contents, i) }
    s.contents * 10 - old
  }
}
module type Arg = {let run: (int, int) => int}
module Use = (A: Arg) => {
  @inline
  let twice = (p, q) => A.run(q, p) * 100 + A.run(p, q)
}
module Add = {let start = 5; let step = (a, b) => a + b}
module Applied = Make(Add)
// the assignment stands only in a closure
@inline
let inClosure = (p, q) => (r, k) => {
  let s = ref(p)
  let old = s.contents
  for i in 0 to r { s := s.contents + i * q }
  k(old)
  s.contents - old
}
@inline
let inArgument = (xs, p) => xs->Array.map(x => {
  let s = ref(x)
  let old = s.contents
  if p { s := s.contents + 1 }
  s.contents * 10 - old
})
