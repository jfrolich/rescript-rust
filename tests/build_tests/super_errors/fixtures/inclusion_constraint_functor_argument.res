// The same through a functor argument.
module type A = {
  type t<'p> = 'a constraint 'p = ('a, 'b)
}
module type B = {
  type t<'p> = 'a constraint 'p = ('b, 'a)
}
module F = (X: A): B => X
