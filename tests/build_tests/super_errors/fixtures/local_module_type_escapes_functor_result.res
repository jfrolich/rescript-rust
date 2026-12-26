let f = () => {
  module F = (X: {}) => {module type S = {let v: int}
module M = {let v = 1}
let x = module(M: S)}
  module R = F({})
  R.x
}
