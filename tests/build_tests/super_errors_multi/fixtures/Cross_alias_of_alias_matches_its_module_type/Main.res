// Read through two aliases, a type and a module type are still those of `Lib.A`.
module type T = {
  module type S = Lib.A.S
  type x = Lib.A.x
}
module Q = Lib.AA
module Whole: T = Q
module Each: T = {
  module type S = Q.S
  type x = Q.x
}

module Q2 = Q
module F = (P: Q2.S) => {}
module G = (P: Lib.A.S) => {
  module H = F(P)
}

let _ = (x: Each.x): string => x
