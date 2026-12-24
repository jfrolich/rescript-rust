// Module types and a functor that name items of enclosing signatures.
module Al = {
  let v = "lib"
}
type t = T(int)
module W = {
  type w = Q(int)
  module Loc = {
    let l = "loc"
  }
  module Make = (P: {let p: int}) => {
    let made = T(P.p)
    module Outer = Al
    module Near = Loc
  }
  module type Holder = {
    let x: t
    module Held = Al
  }
  module X = {
    module type Pair = {
      let x: t
      let w: w
      module Held = Al
    }
  }
}
