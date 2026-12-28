module N = {
  module I = {
    type t = T
    let v = T
  }
}
module N2 = N
module C0 = N2.I
