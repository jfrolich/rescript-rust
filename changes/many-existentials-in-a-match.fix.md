- Rust compiler: a valid pattern with an existential type is no longer refused, or stops the
  compiler, when more than a thousand names come before it: in one case that binds them, in a
  default argument before the parameter, or in a match of, for example, 335 cases with one
  existential type each.
