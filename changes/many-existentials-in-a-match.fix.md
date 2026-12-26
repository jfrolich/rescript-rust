- Rust compiler: a match on a generalized type is no longer refused, or stops the compiler, when its
  patterns bind more than a thousand types and variables, for example 335 cases with one existential
  type each, or one such case after a long default argument.
