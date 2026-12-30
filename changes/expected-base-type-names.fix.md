- The cases of a `switch` or `try` that is a condition, a loop bound, a value of
  a template string or the argument of `assert` no longer give one parameter the
  type name of another. With `type num = int`,
  `let f = (p, q: num, c) => for _ in (switch c { | 1 => q | _ => p }) to 3 { () }`
  infers `int` for `p`, as the OCaml compiler does, and not `num`. Interfaces and
  the generated TypeScript show the inferred name.
