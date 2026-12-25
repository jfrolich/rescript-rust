// The immediacy of a recursive group is computed to its end: an alias of an
// immediate type of the same group is immediate.
module Pair = {
  @immediate
  type rec t = u
  and u = int

  let x: t = 1
}

module Chain = {
  @immediate
  type rec t = t1
  and t1 = t2
  and t2 = t3
  and t3 = int

  let x: t = 2
}

module type S = {
  @immediate
  type rec t = u
  and u = int
}

module M: S = {
  type rec t = u
  and u = int
}
