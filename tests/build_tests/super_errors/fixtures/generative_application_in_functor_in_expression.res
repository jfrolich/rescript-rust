module G = () => {
  type t = A | B
  let x = A
}
module H = (P: {let n: int}) => {
  let f = () => {
    module K = (Q: {let m: int}) => {
      module L = G()
    }
    P.n
  }
}
