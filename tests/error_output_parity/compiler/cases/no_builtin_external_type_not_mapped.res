// error-output-parity: with -bs-no-builtin-ppx, the type of an external is not mapped: @this stays a function
module M = {
  @val external o: @this (int, int) => int = "o"
}
let z: int = M.o
