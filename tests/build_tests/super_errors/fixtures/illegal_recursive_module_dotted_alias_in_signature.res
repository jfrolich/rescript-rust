module rec A: {
  module B = C.D
} = {
  module B = C.D
}
and C: {
  module D: {
    let x: int
  }
} = {
  module D = {
    let x = 1
  }
}
