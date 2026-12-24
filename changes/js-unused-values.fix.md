- An unused object such as `ignore(A(f()))` prints in parentheses, without
  which the output did not parse, an unused external value keeps the import of
  its module, and what stays of any other unused value or conditional is what
  the OCaml compiler prints. A switch after a `let rec` in a branch no longer
  needs a second temporary variable.
