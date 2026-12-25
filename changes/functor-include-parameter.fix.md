- Type checker: a functor's parameter can be included in the argument of another functor. With
  `module Again = G({include P})` in a functor with the parameter `P`, the types of the modules in
  `P` could name themselves: valid programs were refused, or stopped the compiler.
