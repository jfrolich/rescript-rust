// `Q` is an abstract module type. The module `Q` beside it has a type `t`, but
// is not what the name `P.Q` means in a package type.
module F = (
  P: {
    module type Q
    module Q: {
      type t
    }
  },
) => {
  type p = module(P.Q with type t = int)
}
