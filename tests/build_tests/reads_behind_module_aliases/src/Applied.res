module F = (X: {}) => {
  include Top
}
module I = F({})
let x = I.K.f(~a=1, ~b=2)
