- Type checker: the types of a module inside a functor's result (`module N = F(Arg)`, then `N.J.c`
  where `J` is an alias in `F`) no longer stop the compiler, and those of a functor with two
  arguments are found.
