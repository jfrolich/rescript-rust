// error-output-parity: the first refused external in source order
let f = () => {
  module M = {
    @val external a: (@as(1.5) _, int) => int = "a"
  }
  module N = {
    @get external b: (int, int) => int = "b"
  }
  M.a(1)
}
