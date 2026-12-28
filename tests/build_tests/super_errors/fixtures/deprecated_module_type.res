// Every place that names a module type reports a deprecated one. One inside
// `module(..)` is reported twice, one in a recursive module once.
@deprecated("Use New instead")
module type Old = {
  type t
  let x: int
}
@deprecated({reason: "Use New instead", migrate: New.t()})
module type Migrated = {
  type t
  let x: int
}

module type Same = Old
module type With = Old with type t = int
module Constrained: Migrated = {
  type t = int
  let x = 1
}
module Functor = (X: Old): Old => X
module type FunctorType = (X: Old) => Old
module type Items = {
  include Old
  module Inner: Old
  let packed: module(Old)
}
module rec Recursive: Old = {
  type t = int
  let x = 1
}
type packed = module(Old with type t = int)
let unpack = (module(X: Old)) => X.x
let pack = () => module(Constrained: Old)

@warning("-3")
module type Silent = Old
