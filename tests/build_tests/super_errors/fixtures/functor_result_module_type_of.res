// `N` is `F(A2)`: a functor whose result is `F(X)` for any `X` does not fit.
module type E = {type t}
module F = (X: E) => {
  type box = Box(X.t)
}
module A2 = {type t = string}
module B = {type t = int}
module N = F(A2)
module Ho = (F0: (X: E) => module type of N) => F0(B)
module HF = Ho(F)
