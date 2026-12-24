// The type of an external or a primitive is an abbreviation. What it does is
// decided by the type behind it, where the external is exported through a
// signature and where it is applied beside the abbreviation.
type i = int
type s = string
type b = bool
type h = unit
type o<'a> = option<'a>
type k<'a> = unit
type cmp<'a> = ('a, 'a) => bool
module A: {let e: (i, i) => bool} = {external e: ('a, 'a) => bool = "%equal"}
module B: {let e: (s, s) => bool} = {external e: ('a, 'a) => bool = "%lessthan"}
module C: {let e: (b, b) => bool} = {external e: ('a, 'a) => bool = "%equal"}
module D: {let e: (b, b) => int} = {external e: ('a, 'a) => int = "%compare"}
module E: {let e: (s, s) => int} = {external e: ('a, 'a) => int = "%compare"}
module F: {let e: cmp<i>} = {external e: ('a, 'a) => bool = "%equal"}
module G: {let g: h} = {@val external g: h = "g"}
module H: {let g: int => h} = {@val external g: int => h = "g"}
module I: {type t = unit; let g: t} = {type t = unit; @val external g: t = "g"}
module J: {type t = int; let e: (t, t) => bool} = {type t = int; external e: ('a, 'a) => bool = "%equal"}
module type S = {type t; let e: (t, t) => bool}
module K: S with type t = int = {type t = int; external e: ('a, 'a) => bool = "%equal"}
module L: S = {type t = int; external e: ('a, 'a) => bool = "%equal"}
module type U = {type t = unit; let g: t}
module Fn = (X: U) => {let a = X.g}
module M = Fn({type t = unit; @val external g: t = "g"})
module N: {let add: (i, i) => i} = {external add: ('a, 'a) => 'a = "%add"}
module O: {let add: (s, s) => s} = {external add: ('a, 'a) => 'a = "%add"}
module P: {type v = A | B; let e: (v, v) => bool} = {type v = A | B; external e: ('a, 'a) => bool = "%equal"}
module X = {
  type i = int
  type s = string
  type b = bool
  type h = unit
  external add: ('a, 'a) => 'a = "%add"
  let a = (x: i, y: i) => x + y
  let c = (x: s, y: s) => x + y
  let d = (x: s, y: s) => x == y
  let e = (x: b, y: b) => x == y
  let f = (x: b, y: b) => compare(x, y)
  let g = (x: i, y: i) => (x < y, max(x, y))
  @val external g2: int => h = "g"
  let h = () => g2(1)
  let u = (): h => { ignore(1); g2(2) }
  let k = add
  let l: (i, i) => i = add
  let m: (s, s) => bool = \"=="
  let n = (x: i) => -x
}

module Constrained: {
  let g: k<list<unit>>
} = {
  @val external g: k<list<unit>> = "g"
}
