module type S = {
  module K: {
    let f: (~a: int, ~b: int) => int
  }
}
module I: S = Top
