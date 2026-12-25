// The constraint of `t` names a type of the same module.
module rec M: {
  type k = int
  type t<'a> = private 'a constraint 'a = k
  type u<'a> = private array<k> constraint 'a = array<k>
} = M

module rec A: {
  type k = B.k
  type t<'a> = private {"key": 'a} constraint 'a = k
} = A
and B: {
  type k = string
  type t<'a> = private A.t<'a> constraint 'a = k
} = B
