// error-output-parity: with -bs-no-builtin-ppx, a redundant @string in a nested module and its signature
module M: {
  @val external w: @string [#a | #b] => unit = "w"
} = {
  @val external w: @string [#a | #b] => unit = "w"
}
