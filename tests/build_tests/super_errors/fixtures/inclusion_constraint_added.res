// Only the implementation has a constraint.
module M: {
  type t<'p> = int
} = {
  type t<'p> = int constraint 'p = string
}
