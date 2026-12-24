// The items of `module type of` a nested module name each other, not the
// module they are taken from.
module type S = module type of Enclosing_name_typeof_lib.W
module M: S = {
  type w = Q(int)
  module Loc = {
    let l = "own"
  }
  module X = {
    module Near = Loc
    let q = Q(8)
    module Y = {
      module Near = Loc
      let z = Q(9)
    }
  }
}
