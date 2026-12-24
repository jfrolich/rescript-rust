// The tag `a` holds the other half of the pair.
module M: {
  type t<'p> = private [> #a('b)] constraint 'p = ('b, 'c)
} = {
  type t<'q> = [#a('b) | #b] constraint 'q = ('c, 'b)
}
