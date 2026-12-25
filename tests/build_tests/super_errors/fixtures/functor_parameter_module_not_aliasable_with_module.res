// The alias `In` of the replaced `Q` names a module below the functor's
// parameter.
module type S = {
  module In: {
    let v: int
  }
  module type U = {
    module In = In
  }
  module Al: U
}

module F = (P: S) => {
  module type T = {
    module Q: module type of P.Al
  }
  module type R = T with module Q = P.Al
}
