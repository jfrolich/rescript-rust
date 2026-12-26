module type S = {type t}
module H = (P: {let p: module(S)}) => {
  let f = () => {
    module K = (Q: {let m: int}) => {
      module L = unpack(P.p)
    }
    1
  }
}
