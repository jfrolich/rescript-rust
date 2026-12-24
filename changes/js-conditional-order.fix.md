- `if !c { e } else { e }` prints `c` without the `!`, a `switch` in the `try`
  of a self-recursive function prints as elsewhere, and a variable bound before
  a guard keeps its place when another case is `ignore(...)`, all as the OCaml
  compiler prints them.
