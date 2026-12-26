// Where a functor may make types of its own: in an expression, in the body of a
// generative functor inside it and in `module type of`. None is its own body.

module Make = () => {
  type t = A | B
  let x = A
}

module InExpression = (P: {let n: int}) => {
  let read = () => {
    module L = Make()
    switch L.x {
    | L.A => P.n
    | L.B => 0
    }
  }
}

module InGenerative = (P: {let n: int}) => {
  module K = () => {
    module L = Make()
    let n = switch L.x {
    | L.A => P.n + 1
    | L.B => 0
    }
  }
}

module type S = {
  type t
  let x: t
  let get: t => int
}

module Unpacked = (P: {let p: module(S)}) => {
  module K = () => {
    module L = unpack(P.p)
    let n = L.get(L.x)
  }
}

module One = InExpression({
  let n = 1
})
module Two = InGenerative({
  let n = 1
})
module TwoK = Two.K()
module Three = Unpacked({
  let p = module(
    {
      type t = int
      let x = 3
      let get = x => x
    }: S
  )
})
module ThreeK = Three.K()

module TypeOf = (P: {let n: int}) => {
  module type Made = module type of Make()
  module type Holds = module type of {
    module L = Make()
  }
  module L: Made = {
    type t = A | B
    let x = B
  }
  let n = switch L.x {
  | L.A => 0
  | L.B => P.n + 3
  }
}
module Four = TypeOf({
  let n = 1
})
