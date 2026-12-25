open Copied_signature_unit

// The items of `S` are copied from the other unit, those of its `Al` are bound
// here: the two must stay apart in the interface of this unit.
module type S = module type of Sub
module type D = S with type a<'p> := array<'p>
module type T = {
  module Q: S
  module R: D
}
