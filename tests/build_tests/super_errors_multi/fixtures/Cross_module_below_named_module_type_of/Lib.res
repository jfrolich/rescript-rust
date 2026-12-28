module M = {
  module type S = {
    type t
    let v: t
    let pair: (t, int)
  }
  module C: S = {
    type t = int
    let v = 1
    let pair = (1, 1)
  }
}
