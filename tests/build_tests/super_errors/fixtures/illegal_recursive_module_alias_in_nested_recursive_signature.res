module rec A: {
  module rec X: {
    module B = C
  }
} = {
  module rec X: {
    module B = C
  } = {
    module B = C
  }
}
and C: {
  let x: int
} = {
  let x = 1
}
