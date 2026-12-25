- Type checker: the result of a functor applied to an unnamed structure has the argument's types
  where the parameter's types name each other. With `type s = float` and `type t = s` in the
  argument of `F`, a value of type `t` from `module R = F({...})` had the type `s`, which nothing
  outside the argument binds: valid programs were refused, or stopped the compiler.
