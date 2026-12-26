- Type checker: a module type whose name is bound again further in keeps its
  own meaning: `module type T = {module S: T}` in a module `M`, where `T` is the
  module type around `M`. The inner `T` was read for the outer one, and the
  file was refused with "Unbound module S.Q".
- Type checker: a module declared with an abstract module type `Q` has no
  known values. Those of a module `Q` beside the module type were accepted, and
  could be `undefined` at run time. Opening such a module is valid and adds
  nothing; including it is an error.
- Type checker: `module(P with type N.M.t = int)`, where `N` has a module type
  that shares its name with a module, is accepted.
