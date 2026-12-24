// error-output-parity: warnings 101 and 32 of an external in a scope of two attributes
@warning("-101") @warning("+101") @val external silent: (int, @as("x") int) => int = "u"
@warning("+101") @warning("-101") @val external reported: (int, @as("x") int) => int = "u"
module M: {} = {
  @warning("-32") @warning("+32") @val external silent: int => int = "u"
  @warning("+32") @warning("-32") @val external reported: int => int = "u"
}
