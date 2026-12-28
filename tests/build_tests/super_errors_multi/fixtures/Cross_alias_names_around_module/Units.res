module M = {
  type o = O
  module I = {
    type t = T(o)
    let v = (T(O), O)
  }
  module J = {
    let v = I.T(O)
  }
}
