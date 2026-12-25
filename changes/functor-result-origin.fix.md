- Type checker: a type of a functor's result keeps its origin (`F(Arg).c`) when it is reached through
  `module type of`, a module of the result, an alias or a recursive module. Such types were taken for
  one another, so invalid functor arguments and coercions were accepted, or were refused as cyclic.
