module F = (P: {
  module type T
  let p: module(T)
}) => {
  module R = unpack(P.p)
}
