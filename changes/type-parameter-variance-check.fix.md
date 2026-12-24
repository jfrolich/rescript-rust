- Check the variance of type parameters as OCaml does when two parameters are
  one variable, as in `type a<+'p, -'q> = {x: ('p as 'q)}`, and refuse a GADT or
  extension constructor with a type variable that its result does not
  determine. A type whose name starts with `#` is no longer checked, and the
  error for a private type names its actual variance.
