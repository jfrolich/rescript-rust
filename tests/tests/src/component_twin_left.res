// component_twin_right.res has the modules of this unit in the same order.
module Deep = {
  module Deep = {
    let k = "left"
    let show = k => "left shows " ++ k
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
