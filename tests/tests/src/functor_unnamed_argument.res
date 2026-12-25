// The parameter's types name each other, and the argument has no name.
module F = (
  A: {
    type s = float
    type t = s
    type pair<'a> = ('a, t)
    let v: t
    let p: pair<string>
  },
) => {
  let get = () => A.v
  let add = (x: A.t, y: A.s) => (x :> float) +. (y :> float)
  let pair = A.p
}

module R = F({
  type s = float
  type t = s
  type pair<'a> = ('a, t)
  let v = 1.5
  let p = ("p", 2.5)
})

let z: float = R.get()
let sum = R.add(1.5, 2.5)
let (name, value): (string, float) = R.pair

// An abstract type of a module in the parameter is the argument's.
module G = (
  A: {
    module I: {
      type s
      type t = array<s>
      let make: int => s
    }
  },
) => {
  let one = A.I.make(1)
  let many = (x: A.I.t) => x
}

module S = G({
  module I = {
    type s = string
    type t = array<s>
    let make = n => Int.toString(n)
  }
})

let one: string = S.one
let many: array<string> = S.many(["a", one])

module Included = {
  include F({
    type s = float
    type t = s
    type pair<'a> = ('a, t)
    let v = 3.5
    let p = ("q", 4.5)
  })
}

let included: float = Included.get()
