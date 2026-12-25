// The twin of the other `same_shape` unit: the same modules in the same order,
// so the identifiers of the two units have the same stamps.
module X = {
  module Other = {
    module Al = {
      module W = {
        let right = "right"
      }
    }
  }
  module type S = {
    module In = Other.Al
  }
  module X: S = {
    module In = Other.Al
  }
}
module Sub = X.X.In
