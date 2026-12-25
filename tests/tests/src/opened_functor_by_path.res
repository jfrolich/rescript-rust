// The module an `open` names is found by its path. Each `F(X)` is the one of
// the module opened, whatever has the module's name or an `F` of its own.
module X = {
  type s = int
  let v = 3
}

// Another module takes the name of the opened one after the open.
module LaterName = {
  module L = Opened_functor
  open L

  module Rest = {
    module L = {
      module type S = Opened_functor.S

      module G = (P: S) => {
        type r = {h: bool}
      }

      module F = (P: S) => {
        module Again = G(P)
        let one: Again.r = {h: true}
      }
    }

    module M = F(X)
  }

  module N = Opened_functor.G(X)
  let same = (x: Rest.M.Again.r): N.r => x
  let one = same(Rest.M.one)
}

// The opened module is one of this unit.
module InUnit = {
  module L = {
    module type S = {
      type s
      let v: s
    }

    module G = (P: S) => {
      type r = {h: P.s}
      let mk = (h: P.s): r => {h: h}
    }

    module F = (P: S) => {
      module Again = G(P)
      let one = Again.mk(P.v)
    }
  }

  open L

  module Rest = {
    module L = {
      type nothing
    }

    module M = F(X)
  }

  module N = L.G(X)
  let same = (x: Rest.M.Again.r): N.r => x
  let one = same(Rest.M.one)
}

// The opened module is the result of a functor.
module OfResult = {
  module Make = (Z: Opened_functor.S) => {
    module type S = Opened_functor.S

    module G = (P: S) => {
      type r = {h: P.s}
      let mk = (h: P.s): r => {h: h}
    }

    module F = (P: S) => {
      module Again = G(P)
      let one = Again.mk(P.v)
    }

    let unused = Z.v
  }

  module L = Make(X)
  open L
  module M = F(X)
  module N = L.G(X)
  let same = (x: M.Again.r): N.r => x
  let one = same(M.one)
}

// The opened module is a functor's parameter.
module OfParameter = {
  module type L = module type of Opened_functor

  module Use = (Q: L) => {
    open Q
    module M = F(X)
    module N = Q.G(X)
    let same = (x: M.Again.r): N.r => x
    let one = same(M.one)
  }

  include Use(Opened_functor)
}

// Of two opens the last that has the functor counts, for `F` and not for the
// `G` in its result.
module TwoOpens = {
  module Other = {
    module G = (P: Opened_functor.S) => {
      type r = {g: P.s}
    }
  }

  open Opened_functor
  open Other
  module M = F(X)
  module N = Opened_functor.G(X)
  let same = (x: M.Again.r): N.r => x
  let one = same(M.one)
  module Mine = G(X)
  let mine: Mine.r = {g: 4}
}
