// `N` has the abstract module type `Q`: there is nothing to include.
module type X = {
  module type Q
  module Q: {
    let v: int
  }
  module N: Q
}
module F = (P: X) => {
  include P.N
  let y = v
}
