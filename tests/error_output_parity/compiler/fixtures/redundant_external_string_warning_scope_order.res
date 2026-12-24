// error-output-parity: the warning attributes of an external apply in the order OCaml reads them, from the last
@warning("+103") @warning("-103") @val external on: @string [#a | #b] => unit = "f"
@warning("-103") @val @warning("+103") external off: @string [#a | #b] => unit = "f"
module type S = {
  @warning("+103") @warning("-103") @val external on: @string [#a | #b] => unit = "f"
}
