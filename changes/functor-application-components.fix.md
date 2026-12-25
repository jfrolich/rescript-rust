- Type checker: a module alias inside a functor's result (`module A = Id(X)`, then `A.Y` where `Y` is
  an alias in `Id`) no longer stops the compiler, and the types of a functor with two arguments are
  found.
