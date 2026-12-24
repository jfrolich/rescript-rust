module M = {
  @module("./x") external f: int => int = "f"
  @module("./x") external c: int = "c"
  @module("x") external g: int => int = "g"
}
let a = M.f(1) + M.c + M.g(2)
module F = (X: {let x: int}) => {
  @module("../y") external h: int => int = "h"
  let y = h(X.x)
}
module N = F({let x = 1})
let b = N.h(3)
