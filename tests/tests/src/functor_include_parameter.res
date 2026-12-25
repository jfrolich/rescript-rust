// A functor applied to a structure that includes the parameter of the
// functor around it: the types of the parameter's modules stay the parameter's.
module type S = {
  module I: {
    type s
    type f
    type d = V(s) | W
    let v: s
    let f: f
    let d: d
  }
}

module G = (P: S) => {
  type r = P.I.f
  let r: r = P.I.f
  let v = P.I.v
  let isW = (d: P.I.d) => d == W
}

module Other = (Q: S) => {
  let items = [Q.I.v]
}

module F = (P: S) => {
  module Again = G({include P})
  module Items = Other({include P})
  let d = P.I.d
}

module Included = (P: S) => {
  include G({include P})
  let first = v
}

module Values = {
  module I = {
    type s = float
    type f = (s, int)
    type d = V(s) | W
    let v = 1.5
    let f = (1.5, 2)
    let d = V(1.5)
  }
}

module M = F(Values)
module Copy = {
  include Values
}
module N = F(Copy)

let v: float = M.Again.v
let items: array<float> = N.Items.items
let pairs: array<(float, int)> = [M.Again.r, N.Again.r]
let isW = M.Again.isW(M.d)
let first: float = {
  module R = Included(Values)
  R.first
}

module Plain = (P: {module I: {type s; let v: s}}) => {
  let r = P.I.v
}
module Unnamed = (P: {module I: {type s; let v: s}}) => {
  module Again = Plain({include P})
}
module U = Unnamed({
  module I = {
    type s = string
    let v = "q"
  }
})
let unnamed: string = U.Again.r

// A type the functor declares is the same type from a named argument and from
// an unnamed one.
module type T = {
  module I: {
    type f
    let v: f
  }
}
module Declares = (P: T) => {
  type r = P.I.f
  let r: r = P.I.v
}
module Both = (P: T) => {
  include Declares({include P})
}
module Pair = {
  module I = {
    type f = (float, int)
    let v = (1.5, 2)
  }
}
module Named = Both(Pair)
module Made = Both({include Pair})
let both: array<(float, int)> = [Named.r, Made.r]
