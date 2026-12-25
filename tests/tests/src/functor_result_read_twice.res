// `N` and `H` are both `F(Arg)`: a third unit may use one for the other.
module type E = {type t}
module Arg = {type t = string}
module F = (X: E) => {
  type k = Key(string)
  type box<'a> = {inside: 'a}
  type sealed<'a> = private Sealed('a)
  let key = s => Key(s)
  let box = x => {inside: x}
}
module N = F(Arg)
module H: module type of N = N
