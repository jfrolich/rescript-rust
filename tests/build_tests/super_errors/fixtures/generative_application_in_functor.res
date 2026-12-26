module G = () => {
  type t = A | B
  let x = A
}
module H = (P: {let n: int}) => {
  module L = G()
  let f = P.n
}
