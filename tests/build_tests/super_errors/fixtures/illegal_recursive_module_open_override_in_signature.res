module rec A: {
  open! C
  let y: int
} = {
  let y = 1
}
and C: {
  let x: int
} = {
  let x = 1
}
