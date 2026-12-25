module rec A: {
  include {
    open C
  }
} = {
  let x = 1
}
and C: {
  let x: int
} = {
  let x = 1
}
