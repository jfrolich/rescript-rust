module type S = {
  module rec A: {
    module B = C
  }
  and C: {
    let x: int
  }
}
