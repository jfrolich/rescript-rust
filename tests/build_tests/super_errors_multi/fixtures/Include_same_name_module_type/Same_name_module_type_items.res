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
