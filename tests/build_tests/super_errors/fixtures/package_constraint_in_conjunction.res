// The two types of the tag are compared when the interface of the file is made.
module type P = {
  module type R = {
    type t
  }
  module Q: R
}
module type P2 = {
  module type R = {
    type t
  }
  module Q: R
}
type p = module(P with type Q.t = int)
type q = module(P2 with type Q.t = int)
external g: [< #a(p) & (q)] => int = "g"
