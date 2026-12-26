// `Make: T` is a functor, though its declaration has only the name of the
// functor type: `Make(Arg).t` is `private int` wherever it is seen.
module type T = (Arg: {type t}) => {
  type t = private int
  type args = private array<Arg.t>
  let v: t
  let args: args
}

module type Uses = {
  module Make: T
}

module Arg = {
  type t = int
}

module Make: T = (Arg: {type t}) => {
  type t = int
  type args = array<Arg.t>
  let v = 1
  let args = []
}

module One = Make(Arg)
module Two = Make(Arg)

let toInt = (x: One.t) => (x :> int)
let both = toInt(One.v) + toInt(Two.v)

module Use = (U: Uses) => {
  module Result = U.Make(Arg)
  let v = (Result.v :> int)
  let args = (Result.args :> array<int>)
}

// A functor type whose result is a functor type by name.
module type Curried = (A: {type t}) => T

module UseCurried = (Make: Curried) => {
  module First = Make(Arg)
  module Second = First(Arg)
  let v = (Second.v :> int)
}

// The name is bound in the module that declares the functor, and the private
// type is in a module of the result.
module Inner = {
  type u = int
  module type T = (Arg: {type t}) => {
    module Types: {
      type t = private u
    }
    let v: Types.t
  }
  module Make: T = (Arg: {type t}) => {
    module Types = {
      type t = u
    }
    let v = 3
  }
}

module type UsesInner = {
  module Make: Inner.T
}

module FromInner = Inner.Make(Arg)
let inner = (FromInner.v :> int)
