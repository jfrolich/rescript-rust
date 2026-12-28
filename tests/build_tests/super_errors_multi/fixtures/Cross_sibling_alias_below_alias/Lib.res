module M = {
  type o = O
  module I = {
    let v = O
  }
  module J = I
}
