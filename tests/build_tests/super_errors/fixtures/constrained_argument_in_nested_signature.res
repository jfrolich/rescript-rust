// The nested signature's `l` is `string`; the outer one is `int`.
type c<'p> constraint 'p = int
module type S = {
  type l = int
  module N: {
    type l = string
    type u = c<l>
  }
  type u = c<l>
}
