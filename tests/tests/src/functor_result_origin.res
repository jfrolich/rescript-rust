// The types of a functor's result reached through other modules are the
// functor's: `N.c`, `N.I.c`, `Q.J.c` and `Rc.W.c` name `F(Arg)`'s.
module F = (X: {}) => {
  module I = {
    type c<'a> = {x: 'a}
    let make = x => {x: x}
  }
  module J = I
  type t<'a>
  external wrap: 'a => t<'a> = "%identity"
}
module Arg = {}
module N = F(Arg)

let nested: N.J.c<string> = {x: "nested"}
let coerced = (nested :> N.I.c<string>)

module rec Rc: {
  module W: module type of N
} = {
  module W = N
}
let wrapped: Rc.W.t<int> = N.wrap(1)

module Outer = {
  module Fn = (X: {}) => {
    module I = {
      type c<'a> = {x: 'a}
    }
    module J = I
  }
  module Arg = {}
  module M = Fn(Arg)
  module K = M.J
}
let outer: Outer.K.c<string> = {x: "outer"}

// The components of a functor applied to two arguments.
module Two = (X: {}, Y: {}) => {
  module I = {
    type c<'a, 'phantom> = Value('a)
  }
  module J = I
}
module T = Two(Arg, Outer.Arg)
module U = T
let two: U.J.c<int, string> = Value(2)
let phantom = (x: U.I.c<int, string>) => (x :> T.J.c<int, bool>)
let value = switch phantom(two) {
| Value(n) => n
}
