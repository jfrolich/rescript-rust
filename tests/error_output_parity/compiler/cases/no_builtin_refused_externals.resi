// error-output-parity: with -bs-no-builtin-ppx, a refused external of an interface
module F: (
  X: {
    @val external a: (@as(1.5) _, int) => int = "a"
  },
) => {
  @val external b: (@as(1.5) _, int) => int = "b"
}
