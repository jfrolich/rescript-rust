// A constrained parameter takes an abbreviation declared in the same
// signature, or in one around it.
module type S = {
  type l = int
  type c<'p> constraint 'p = int
  type u = c<l>
  module N: {
    type m = l
    type v = c<m>
  }
  type w = c<N.m>
}

module F = (
  X: {
    type event = {"id": int}
    type handler<'e> = {on: 'e => unit} constraint 'e = {..}
    let handle: handler<event> => unit
  },
) => {
  let handle = X.handle
}
