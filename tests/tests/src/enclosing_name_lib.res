// Names of an enclosing signature, one to four signatures further in. The
// modules that use them are in the enclosing_name_* files; each has an item
// `Other` where a name of this file could be looked up by mistake.
module Al = {
  let v = "lib"
}
type t = T(int)
exception Failed(int)
module W = {
  type w = Q(int)
  module Loc = {
    let l = "loc"
  }
  module X = {
    module Al = Al
    module Near = Loc
    module Y = {
      module Outer = Al
      module Near = Loc
      let q = Q(3)
      module Deep = {
        module Outer = Al
        module Near = Loc
        exception Again = Failed
      }
    }
  }
}
