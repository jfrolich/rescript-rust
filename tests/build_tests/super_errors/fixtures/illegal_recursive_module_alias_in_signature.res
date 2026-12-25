module rec A: {
  module B = C
} = {
  module B = C
}
and C: {
  let x: int
} = {
  let x = 1
}
