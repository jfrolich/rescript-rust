- Type checker: a constraint of a package type is applied or reported.
  `unpack(x)` with `x: module(P with type N.Q.t = int)`, where the module type of
  `Q` is named inside `P` itself, is refused with "This module type is not a
  signature"; the constraint was dropped without a word.
