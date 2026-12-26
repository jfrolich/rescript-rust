// A functor whose body declares modules by a name bound outside of it: the
// name is found when the module is reached through the application.
module type S = {
  type t
  let v: t
}

module type F = (X: S) => {
  type u = private int
  let made: u

  module Sub: {
    type i = private array<X.t>
    let i: i
  }
}

module Impl = (X: S) => {
  type u = int
  let made = 1

  module Sub = {
    type i = array<X.t>
    let i = [X.v]
  }
}

module H = (P: {}) => {
  module Make: F = Impl
}

module Names = {
  module type Again = F
}

module Deep = (Q: S, P: {}) => {
  module In = {
    module Make: Names.Again = Impl
  }
}

module Arg = {
  type t = string
  let v = "a"
}

module Applied = H()
module One = Applied.Make(Arg)
module Two = Applied.Make(Arg)
let same = (x: One.u) => (x :> int)

module AppliedDeep = Deep(Arg, ())
module Three = AppliedDeep.In.Make(Arg)

// Another functor type of the same name, where the functor is applied.
module Shadowed = {
  module type F = (X: S) => {
    type u = private string
  }
  module Applied = H({})
  module Again = Applied.Make(Arg)
  let made = (Again.made :> int)
}
