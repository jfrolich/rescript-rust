// The parameter of a record of a functor's result stays part of its type.
module F = (X: {}) => {
  type c<'a> = {x: 'a}
}
module A = {}
module D = {
  module E1 = F(A)
}
let u = (p: D.E1.c<string>) => (p :> D.E1.c<int>)
