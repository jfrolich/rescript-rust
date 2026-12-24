// error-output-parity: @@config turns the built-in PPX off like the flag
@@config({flags: ["-bs-no-builtin-ppx"]})
module M = {
  @val external a: (@as(1.5) _, int) => int = "a"
}
