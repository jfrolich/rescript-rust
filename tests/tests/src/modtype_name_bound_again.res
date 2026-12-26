// A module type bound again further in keeps meaning the one it was written
// with: the submodules of `S: T` are those of the `T` around the inner `T`.
module type T = {
  module Q: {
    type t = int
    let v: t
  }
}

module M = {
  module type T = {
    module S: T
  }
  module F = (P: T) => {
    module R = P.S.Q
    let v: R.t = R.v + 1
  }
  module N = {
    module type T = {
      module S: T
    }
    module F = (P: T) => {
      let v: P.S.S.Q.t = P.S.S.Q.v + 2
    }
  }
}

module Inner = {
  module Q = {
    type t = int
    let v = 40
  }
}
module Outer = {
  module S = Inner
}
module One = M.F(Outer)
module Two = M.N.F({
  module S = Outer
})

// A module and a module type may share a name, and so a path.
module Pair = {
  module type S = {
    module I: {
      type t
      let v: t
    }
  }
  module S: S = {
    module I = {
      type t = string
      let v = "unused"
    }
  }
}

// `N` has an abstract module type: there is nothing in it to open.
module type Hidden = {
  module type Q
  module Q: {
    let v: int
  }
  module N: Q
}
module Open = (P: Hidden) => {
  let v = 5
  open P.N
  let w = v
  module N: P.Q = P.N
}
