- Type checker: accept a type of the same signature as the argument of a constrained parameter. In a module type
  with `type l = int` and `type c<'p> constraint 'p = int`, the type `c<l>` was refused; in a structure it was not.
