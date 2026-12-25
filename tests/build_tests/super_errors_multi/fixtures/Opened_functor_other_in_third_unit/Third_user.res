module type S = {
  type s
  let v: s
}
module G = (P: S) => {
  type r = {h: string}
  let mk = (_: P.s): r => {h: "x"}
}
module N = G(Third_middle.X)
let f = (x: Third_middle.M.Again.r): N.r => x
