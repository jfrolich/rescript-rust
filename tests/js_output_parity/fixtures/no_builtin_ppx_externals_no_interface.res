// Compiled with -bs-no-builtin-ppx: the type checker still resolves the
// externals, wherever a declaration of one is.
@module("path") external top: string => string = "dirname"

module Nested = {
  @module("path") external join: (string, string) => string = "join"
  module Deeper = {
    @send external trim: string => string = "trim"
  }
}

module Constrained: {
  @module("path") external base: string => string = "basename"
} = {
  @module("path") external base: string => string = "basename"
}

module Relative = {
  @module("./sibling") external helper: (@as(0x10) _, int) => int = "helper"
}

module type Clock = {
  @val external now: unit => float = "Date.now"
}

module Clock: Clock = {
  @val external now: unit => float = "Date.now"
}

module Functor = (
  X: {
    @get external size: array<int> => int = "length"
  },
) => {
  @send external push: (array<int>, @as(1) _, int) => unit = "push"
  let grow = a => {
    push(a, 2)
    X.size(a)
  }
}

module Applied = Functor({
  @get external size: array<int> => int = "length"
})

include {
  @new external makeDate: unit => {..} = "Date"
}

module type Shape = module type of {
  @val external area: int => int = "area"
}

module rec Even: {
  @val external even: int => bool = "isEven"
  let test: int => bool
} = {
  @val external even: int => bool = "isEven"
  let test = n => even(n) || Odd.test(n)
}
and Odd: {
  @val external odd: int => bool = "isOdd"
  let test: int => bool
} = {
  @val external odd: int => bool = "isOdd"
  let test = n => odd(n)
}

let firstClass = module(
  {
    @val external now: unit => float = "Date.now"
  }: Clock
)

let local = () => {
  module L = {
    @obj external make: (~size: int, ~kind: @as("k") _) => {"size": int} = ""
    @set_index external set: (array<int>, int, int) => unit = ""
  }
  L.set([1], 0, 2)
  L.make(~size=1)
}

let unpacked = (m: module(Clock)) => {
  module M = unpack(m)
  M.now()
}

let results = (
  top("x"),
  Nested.join("a", "b"),
  Nested.Deeper.trim(" x "),
  Constrained.base("x"),
  Relative.helper(1),
  Clock.now(),
  Applied.grow([1]),
  makeDate(),
  Even.test(2),
)
