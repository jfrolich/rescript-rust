// error-output-parity: with -bs-no-builtin-ppx, the implementation's refused external, then the signature's
module M: {
  @val external a: (@as(1.5) _, int) => int = "a"
} = {
  @val external b: (@as(1.5) _, int) => int = "b"
}
