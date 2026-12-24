// Two constraints with no common instance.
module M: {
  type t<'p> = int constraint 'p = bool
} = {
  type t<'p> = int constraint 'p = string
}
