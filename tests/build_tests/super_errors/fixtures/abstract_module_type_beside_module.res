// `N` has the abstract module type `Q`, which says nothing about its values;
// the module `Q` beside it is another thing.
module type X = {
  module type Q
  module Q: {
    let v: int
  }
  module N: Q
}
module F = (P: X) => {
  let y = P.N.v
}
