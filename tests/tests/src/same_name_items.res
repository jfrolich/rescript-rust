// A type, a module type and a module may share one name, and an item may have
// the name of the module it is in.
module M = {
  type \"T" = int
  module type T = {
    type t
    let v: t
  }
  module T = {
    type t = string
    let v = "module"
  }
  module N: T = {
    type t = \"T"
    let v = 3
  }
  let x: \"T" = 4
  let s: T.t = T.v
  module type Uses = {
    module In: T
    let y: \"T"
  }
  module Use = {
    module In = N
    let y = x
  }
  let pack: module(T) = module(T)
  module type V = {
    type t
    let v: t
  }
  module F = (P: V) => {
    include P
    let twice = (v, v)
  }
  module Al = T
}
module H = {
  module Js = {
    type t = K
    module Js = {
      type t = L
    }
    let inner: Js.t = L
  }
  let k: Js.t = K
}

// `Again` is made from the alias `Own` of a parameter.
module type S = {
  type s
  let v: s
}

module G = (P: S) => {
  type r = {h: P.s}
  let one = {h: P.v}
}

module MakeOwn = (P: S) => {
  module Own = P
  module Again = G(Own)
}

module FromAlias = MakeOwn({
  type s = int
  let v = 3
})

module FromStructure = {
  module Own = {
    type s = string
    let v = "own"
  }
  module Again = G(Own)
}
