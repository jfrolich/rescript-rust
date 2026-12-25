module Sub = {
  module F = (P: {type t}) => {
    module Q = {
      module R = {
        module In = Module_lookup_order_target.N
      }
    }
  }
  module Arg = {type t = int}
  module Al = F(Arg)
  module Mid = Al.Q.R
}
