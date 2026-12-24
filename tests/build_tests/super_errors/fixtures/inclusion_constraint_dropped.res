// Only the signature has a constraint.
module M: {
  type t<'p> = int constraint 'p = string
} = {
  type t<'p> = int
}
