// After `include X.A` the alias `In` comes from the module type `X.S`. Each
// use of `In.M` as a module finds the `M` of `X.Y`.

module X = {
  module Y = {
    module M = {
      let v = 2
    }
  }
  module type S = {module In = Y}
  module A: S = {module In = Y}
  module Inline: {module In = Y} = {module In = Y}
  module Plain = {module In = Y}
}

module type V = {let v: int}

module Double = (P: V) => {
  let w = P.v * 2
}

module Name = {
  include X.A
  module Sub = In.M
}

module Open = {
  include X.A
  open In.M
  let y = v
}

module Include = {
  include X.A
  include In.M
}

module Argument = {
  include X.A
  module R = Double(In.M)
}

module TypeOf = {
  include X.A
  module type T = module type of In.M
  module Again: T = In.M
}

module Pack = {
  include X.A
  let packed = module(In.M: V)
  module Again = unpack(packed)
}

module Unpack = {
  include unpack(module(X.A: X.S))
  module Sub = In.M
}

module InFunctor = (P: X.S) => {
  include P
  module Sub = In.M
}

module Applied = InFunctor(X.A)

// A module type that includes `X.S` names `In.M` too.
module type InSignature = {
  include X.S
  module Sub: module type of In.M
}

module Signature: InSignature = {
  include X.A
  module Sub = In.M
}

include X.A
module Sub = In.M
