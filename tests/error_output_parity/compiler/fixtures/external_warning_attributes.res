// error-output-parity: malformed and preprocessor warnings of externals, each reported once
@warning(1) @val external a: int => int = "a"
@ppwarning("first") @ppwarning("second") @val external b: int => int = "b"
@warning("-22") @ppwarning("read first") external c: int => int = "%identity"
@ppwarning("silenced") @warning("-22") @module("./x") external d: int => int = "d"
@ppwarning("relative") @module("./x") external e: int => int = "e"
module type S = {
  @warning("zz") @val external f: int => int = "f"
  @ppwarning("value") let g: int
}
