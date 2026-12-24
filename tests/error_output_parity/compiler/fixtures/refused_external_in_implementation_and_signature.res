// error-output-parity: an external is resolved where its declaration is typed: the implementation, then the signature
module M: {
  @val external f: (@as(1.5) _, int) => int = "f"
} = {
  @val external f: (@as(1.5) _, int) => int = "f"
}
