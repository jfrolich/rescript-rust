// Only the signature ties the two parameters.
module M: {
  type t<'p, 'q> = ('p, 'q) constraint 'p = 'q
} = {
  type t<'p, 'q> = ('p, 'q)
}
