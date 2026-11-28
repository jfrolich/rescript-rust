- Compute the variance and the immediacy of a recursive group of types to
  their end, as OCaml does: a chain of more than 32 types no longer hides a
  contravariant parameter, and an `@immediate` alias of an immediate type of
  its own group is accepted.
