module Arg = {
  type u = int
}
module Impl: {
  module Make: (X: {type u}) => {
    type t = private [> #a]
  }
} = {
  module Make = (X: {type u}) => {
    type t = [#a]
  }
}
module Use = (M: {
  module Make: (X: {type u}) => {
    type t = private [> #a]
  }
}) => {
  module R = M.Make(Arg)
  let widen = (x: R.t) => (x :> [> #a])
}
module Q = Use({module Make = Impl.Make})
