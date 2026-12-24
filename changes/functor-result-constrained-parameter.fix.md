- Type checker: a type with a constrained parameter from a functor's result is accepted again where
  the constraint names another type of that result: with `type k = string` and
  `type c<'a> = {x: 'a} constraint 'a = k` in `F`, `module N = F(Arg)` gives `N.c<string>`.
