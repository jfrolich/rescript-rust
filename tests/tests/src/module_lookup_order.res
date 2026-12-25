// `X.Mid.In` is an alias of a module of another unit; in `module type of X` it
// is written out as a signature. Reading a type through `X` before or after
// the module type is made does not change either.
module TypeFirst = {
  module X = {
    include Module_lookup_order_items.Sub
  }
  module type S = module type of X
  let c = (x: X.Mid.In.t): Module_lookup_order_items.Sub.Al.Q.R.In.t => x
  module Y: S = X
}

module ValueFirst = {
  module X = {
    include Module_lookup_order_items.Sub
  }
  let c = (x: X.Mid.In.t): Module_lookup_order_items.Sub.Al.Q.R.In.t => x
  module type S = module type of X
  module Y: S = X
}

module FunctorFirst = {
  module X = {
    include Module_lookup_order_items.Sub
  }
  module G = X.F(X.Arg)
  let c = (x: G.Q.R.In.t): X.Al.Q.R.In.t => x
  module type S = module type of X
  module type T = module type of G
  module Z: T = G
}
