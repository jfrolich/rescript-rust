// `module type of` through an alias of a module with the name of its file.
open Mocha
open Test_utils

module Wrapped = Module_named_as_its_file.Wrapped.Alias
module Impl: module type of Wrapped.Impl = Wrapped.Impl

module type Shape = {
  type t
  let make: unit => t
}
module type Holder = {
  module Held: Shape
  let held: Held.t
}
module Constrained: Holder with module Held = Wrapped.Impl = {
  module Held = Wrapped.Impl
  let held = Held.make()
}
module Replaced: Holder with module Held := Wrapped.Impl = {
  let held = Wrapped.Impl.make()
}

module type Packed = module type of Wrapped.Impl
let packed: module(Packed) = module(Wrapped.Impl)
module Unpacked = unpack(packed)

module Included: {
  include module type of Wrapped.Impl
  let twice: unit => int
} = {
  include Wrapped.Impl
  let twice = () => make() * 2
}

describe("The module type of a module named as its file", () => {
  test("the module type of a module behind such an alias", () => {
    eq(__LOC__, Impl.make(), 4)
    eq(__LOC__, Constrained.held + Replaced.held, 8)
    eq(__LOC__, Unpacked.make(), 4)
    eq(__LOC__, Included.twice(), 8)
  })
})
