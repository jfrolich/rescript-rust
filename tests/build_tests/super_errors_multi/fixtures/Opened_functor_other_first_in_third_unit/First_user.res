module G = (P: First_functors.S) => {
  type r = {h: string}
}
module N = G(First_middle.X)
let f = (x: First_middle.M.Again.r): N.r => x
