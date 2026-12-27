module type Same = Legacy.S
module Constrained: Legacy.S = {
  let x = 1
}
module Functor = (X: Legacy.S) => {
  let y = X.x
}
let unpack = (module(X: Legacy.S)) => X.x
