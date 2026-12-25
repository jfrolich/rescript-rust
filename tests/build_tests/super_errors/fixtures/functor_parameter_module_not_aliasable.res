// A signature can't state that a module is an alias of a functor's parameter,
// or of a module below it: the parameter has no run time path outside.
module type S = {
  module M: {
    let v: int
  }
}

module F = (X: S) => {
  module type T = {
    module N = X.M
  }
  module Y = {
    module N = X.M
  }
  let packed = module(Y: T)
}
