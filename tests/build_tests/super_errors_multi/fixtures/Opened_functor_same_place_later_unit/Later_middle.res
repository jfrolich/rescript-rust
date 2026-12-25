module type S = {
  type s
  let v: s
}
module G = (P: S) => {
  type r = {h: string}
  let mk = (_: P.s): r => {h: "x"}
}
module X = {
  type s = int
  let v = 3
}
module N = G(X)
open Later_functors
module M = F(X)
