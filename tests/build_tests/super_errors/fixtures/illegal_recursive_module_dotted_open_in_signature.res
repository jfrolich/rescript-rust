module rec A: {
  open C.D
  let y: int
} = {
  let y = 1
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
