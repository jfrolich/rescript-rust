module type S = {
  type l = int
  module type Inner = {
    type l = bool
  }
  type c<'p> constraint 'p = bool
  type u = c<l>
}
