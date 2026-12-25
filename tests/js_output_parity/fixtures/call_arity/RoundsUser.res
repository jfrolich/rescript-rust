let h0 = Rounds.f0(1)
let h1 = Rounds.f1(1)
let h2 = Rounds.f2(1)
let h3 = Rounds.f3(1)
let k0 = y => h0(y)
let k1 = y => h1(y)
let k2 = y => h2(y)
let k3 = y => h3(y)
let g = (a, b) => Rounds.Sub.go(a, b)
let m = a => Rounds.Sub.make(a)
let d = a => Rounds.Sub.Deep.make(a)
let inner = () => { let q = a => Rounds.Sub.make(a); (q, q, x => h2(x)) }
module X = {let id = (x: int) => x}
module FX = Rounds.F(X)
module Alias = Rounds.Sub
let al = a => Alias.make(a)
let al2 = (a, b) => Alias.go(a, b)
