module W = {
  type w = Q(int)
  module Loc = {
    let l = "lib"
  }
  module X = {
    module Near = Loc
    let q = Q(1)
    module Y = {
      module Near = Loc
      let z = Q(2)
    }
  }
}
