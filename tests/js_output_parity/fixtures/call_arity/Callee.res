@val external log: 'a => unit = "console.log"
// Too long to be inlined.
let big = (x, y) => {
  log(x)
  log(y)
  log(x)
  log(y)
  log(x)
  x + y
}
let one = x => {
  log(x)
  log(x)
  log(x)
  log(x)
  log(x)
}
// A function that returns one: its first group is one argument.
let steps = x => {
  log(x)
  log(x)
  log(x)
  log(x)
  (y, z) => {
    log(y)
    log(z)
    log(x)
  }
}
module Functor = (X: {let a: int}) => {
  let b = X.a
}
module Two = (X: {let a: int}, Y: {let c: int}) => {
  let b = X.a + Y.c
}
