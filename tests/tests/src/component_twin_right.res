// See component_twin_left.res.
module Deep = {
  module Deep = {
    let k = "right"
    let show = k => "right shows " ++ k
  }
  module Sub = {
    module Al2 = {
      module W = Deep
      module X = {
        module type S7 = {
          module In = W
        }
        module Al: S7 = {
          module In = W
        }
      }
    }
    module Al: module type of Al2.X.Al = Al2.X.Al
  }
}
