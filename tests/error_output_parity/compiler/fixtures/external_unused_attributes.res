// error-output-parity: unused attributes on an external and in its type
@as("own") @val external f: (@as("argument") int, @as(4611686018427387903) _) => int = "f"
module type S = {
  @as("own") @val external f: (@as("argument") int) => int = "f"
}
