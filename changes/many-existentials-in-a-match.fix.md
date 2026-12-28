- Rust compiler: a valid pattern with an existential type is no longer refused, or stops the
  compiler, when more than a thousand names come before it: in one case that binds them, in a
  default argument before the parameter, or in a match of, for example, 335 cases with one
  existential type each.
- Rust compiler: a function with an optional parameter that has a default before a pattern with
  an existential type, as in `(~d=1, K(v, h)) => h(v)`, no longer stops the compiler or is refused.
