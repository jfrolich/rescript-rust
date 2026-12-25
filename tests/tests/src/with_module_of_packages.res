// The signatures below are read by `with_module_of_packages_test`: `Holder`
// names the package's module type by its own `Named`, and so must the module
// that replaces it.
module Held = {
  module Al = {
    type t = K(int)
    let k = K(1)
    let read = (K(n)) => n
  }
  module type Named = {
    module In = Al
  }
  module Constrained: Named = {
    module In = Al
  }
  let pack = module({module In = Al}: Named)
  module Below = {
    module type OfConstrained = {
      module In = Constrained.In
    }
    module Read = (P: {module In = Constrained.In}) => {
      let value = P.In.read(P.In.k)
    }
    let pack = module({module In = Constrained.In}: OfConstrained)
  }
}

module type Holder = {
  module Q: module type of Held
}

module type Taker = {
  module Q: module type of Held
  let v: int
}

module Make = (P: {let v: int}) => {
  module Q = {
    module type Named = {
      let v: int
    }
    let pack = module({let v = P.v}: Named)
  }
  module type Holder = {
    module Q: module type of Q
  }
}
module Made = Make({let v = 3})
