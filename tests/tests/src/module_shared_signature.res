// The type of `O` holds the signature of `Al` twice: as it is and as the
// module type the functor `G` takes. Both copies declare the same `t`.
module Al = {
  let v = "x"
  module type B = {
    type t
    let k: t
  }
  module G = (P: B) => {
    module In = P
  }
}
module type H = {
  module Q: {
    let v: string
  }
}
module O: H with module Q = Al = {
  module Q = Al
}

module type Copy = module type of Al
module Same: Copy = Al

// `Sub` beside a module of its type.
module Outer = {
  module X = {
    module Sub = {
      module Sub = {
        type t = K
        let show = (K) => "k"
      }
      module Other: module type of Sub = Sub
    }
  }
}
module Deep: module type of Outer.X = Outer.X
let all = (O.Q.v, Same.v, Deep.Sub.Other.show(Deep.Sub.Other.K))
