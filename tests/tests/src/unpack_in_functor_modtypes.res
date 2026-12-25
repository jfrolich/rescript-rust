// Module types without a type of their own, for `Unpack_in_functor`.

module type V = {let v: int}
module type Again = V
module type Equation = {
  type t = int
  let v: t
}
module type Nested = {module S: V}
module type Functor = (P: V) => V

module One = {
  let v = 1
}

// This one has a type of its own.
module type Abstract = {
  type t
  let v: int
}
