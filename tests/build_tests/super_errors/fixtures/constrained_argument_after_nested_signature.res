// After the nested signature, `l` is the outer one again.
type c<'p> constraint 'p = int
module type S = {
  type l = string
  module N: {
    type l = int
    type u = c<l>
  }
  type u = c<l>
}
