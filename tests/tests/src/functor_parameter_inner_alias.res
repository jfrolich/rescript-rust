// The parameter's `N` is an alias of `Lib`, so `P.N.Al` is a module that exists:
// a module bound to it has its value.
module Lib = {
  module Al = {
    let v = "al"
    module Deep = {
      let w = "deep"
    }
    module In = Deep
  }
}

module Make = (P: {module N = Lib}) => {
  module Q = P.N.Al
  module Typed: {
    module Q: {
      let v: string
    }
  } = {
    module Q = P.N.Al
  }
  module Deep = P.N.Al.Deep
  module In = P.N.Al.In
  let inside = Q.v ++ Typed.Q.v ++ Deep.w
}

module Made = Make({
  module N = Lib
})
