// The module type of `N.Q` is named inside the package's own module type. It
// is not known outside of it, so the constraint cannot be put on `t`.
module type P = {
  module N: {
    module type R = {
      type t
      let v: t
    }
    module Q: R
  }
}
let f = (x: module(P with type N.Q.t = int)) => {
  module M = unpack(x)
  1
}
