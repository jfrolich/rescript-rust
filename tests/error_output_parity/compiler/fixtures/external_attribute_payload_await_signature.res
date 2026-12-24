// error-output-parity: attributes of an external in a module type are mapped
module type S = {
  @foo({let g = () => await 1
  g}) @val external f: int => int = "f"
}
