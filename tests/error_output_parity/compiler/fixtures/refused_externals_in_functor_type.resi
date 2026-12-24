// error-output-parity: the first refused external of a functor type
module F: (
  X: {
    @val external a: (@as(1.5) _, int) => int = "a"
  },
) => {
  @val external b: (@as(1.5) _, int) => int = "b"
}
