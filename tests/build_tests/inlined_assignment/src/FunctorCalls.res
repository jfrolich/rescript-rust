open Functors
module Mul = {let start = 2; let step = (a, b) => a * 2 + b}
module M = Make(Mul)
module E = Eager(Mul)
module Arg1 = {
  let run = (p, q) => { let s = ref(p); let old = s.contents; while s.contents < q { s := s.contents + 2 }; s.contents * 10 - old }
}
module U = Use(Arg1)
let sum = (p, q) => M.sum(q, p)
let nested = (p, q) => M.nested(q)(p)
let lazySum = (p, q, k) => M.lazySum(q, p, k)
let total = () => E.total
let twice = (p, q) => U.twice(q, p)
let applied = (p, q) => Applied.sum(q, p) + Applied.nested(q)(p)
let appliedLazy = (p, q, k) => Applied.lazySum(q, p, k)
let closure = (p, q, k) => inClosure(q, p)(p, k)
let closureKept = (p, q, k) => { let f = inClosure(q, p); f(1, k) * 100 + f(p, k) }
let argument = (p, q) => inArgument([p, q], p < q)
