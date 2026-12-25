// `W` is declared with a module type by name. The name is no alias: the path
// of `Other.In.W` is that of `M.W`, whatever `S` is.
module M = {
  module type S = {let v: string}
  module W: S = {
    let v = "far"
  }
  module Z = {
    module Q = {
      module W = W
    }
  }
}
module type T = {module In = M}
module Other: T = {module In = M}
module X: module type of Other.In.W = Other.In.W
module Y = {
  include Other.In.W
}
module N = {
  include M.Z.Q.W
}
let here = (X.v, Y.v, N.v)
