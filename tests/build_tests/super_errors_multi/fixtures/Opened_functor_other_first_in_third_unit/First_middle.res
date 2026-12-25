open First_functors
module X = {
  type s = int
  let v = 3
}
module M = F(X)
