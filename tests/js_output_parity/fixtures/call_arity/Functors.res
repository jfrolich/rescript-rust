// Functors applied in steps, and with a functor's result as argument: a function
// that makes one call is its callee when the callee has as many parameters.
module Inner = {
  module F0 = (Q: {let q: int}) => (P: {let id: int => int}) => { let r = (x: int) => P.id(x); let q = Q.q }
  module F = F0({let q = 7})
  module X = {let id = (x: int) => x}
  module M = F({let id = X.id})
}
@val external ext: 'a => unit = "ext"
external magic: 'a => 'b = "%identity"
module type T = {let id: int => int}
module type U = {let id: int => int; let r: int => int}
module Id = (P: T): U => { let id = P.id; let r = x => P.id(x) }
module H = (F: T => T, P: T) => { module A = F(P); let r = x => A.id(x) }
module Cur = (F: (T) => (T) => T, P: T) => { module A = F(P)(P); let r = x => A.id(x) }
module L3 = (Q: {let q: int}) => (R: {let s: int => int}) => (P: T) => { let r = x => P.id(x); let r2 = x => R.s(x); let q = Q.q }
module L2 = L3({let q = 1})
module L1 = L2({let s = x => x + 1})
module X = {let id = (x: int) => x}
module M3 = L1(X)
module M3b = L3({let q = 1})({let s = x => x + 1})(X)
module IX = Id(X)
module N = Id(IX)
module N2 = L1(IX)
module HX = H(Id, X)
let topw = x => X.id(x)
let topn = x => IX.r(x)
let am = Array.map
let wam = (a, f) => Array.map(a, f)
let wlen = a => Array.length(a)
let wj = (a, s) => Array.joinUnsafe(a, s)
module MA = L1({let id: int => int = magic(Int.toFloat)})
module MB = L1({let id = Math.Int.abs})
module MC = L1({let id = x => List.length(List.make(~length=x, 0))})
module MS = { module Z = { let id = x => { ext(x); ext(x); x } } }
module MD = L1(MS.Z)
let wz = x => MS.Z.id(x)
