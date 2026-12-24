// error-output-parity: an OCaml spelling of an attribute in the type of a nested external
module M: {
  @val external f: int => int = "f"
} = {
  @val external f: (@ocaml.warning("-a") int) => int = "f"
}
