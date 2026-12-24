// The arguments of the constraint are swapped.
module M: {
  type t<'p> = ('a, 'b) constraint 'p = ('a, 'b)
} = {
  type t<'p> = ('a, 'b) constraint 'p = ('b, 'a)
}
