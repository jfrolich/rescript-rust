module Around = {
  module type Named = {
    module Make: {
      type own
      let v: own
    }
  }
  module Impl: Named = {
    module Make = {
      type own = string
      let v = "own"
    }
  }
}

// `Impl` is declared with the name of a module type that stands beside it.
include Around
module Renamed = Around.Impl
