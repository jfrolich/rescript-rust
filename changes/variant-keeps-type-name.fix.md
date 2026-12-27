- Type checker: a polymorphic variant type of another module keeps its name when it is expanded. Error messages write `M.level`
  instead of `[#high | #low]`, and `array<M.tag<'a>>` with `type tag<'a> = [#T(int)]` can no longer hold a weak type variable
  in an exported value, as with the OCaml compiler.
