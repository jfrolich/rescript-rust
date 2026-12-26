module G = () => {
  type t = A | B
  let x = A
}
module H = (P: {let n: int}) => {
  module K = () => {
    module I = (Q: {let m: int}) => {
      module L = G()
    }
  }
}
