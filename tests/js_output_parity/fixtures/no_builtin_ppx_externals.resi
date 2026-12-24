@module("path") external top: string => string = "dirname"

module Nested: {
  @module("path") external join: (string, string) => string = "join"
  module Deeper: {
    @send external trim: string => string = "trim"
  }
}

module Relative: {
  @module("./sibling") external helper: (@as(0x10) _, int) => int = "helper"
}

module type Clock = {
  @val external now: unit => float = "Date.now"
}

module Functor: (
  X: {
    @get external size: array<int> => int = "length"
  },
) => {
  @send external push: (array<int>, @as(1) _, int) => unit = "push"
  let grow: array<int> => int
}

let firstClass: module(Clock)
let local: array<int> => {"size": int}
let unpacked: module(Clock) => float
let results: (string, string, string, string, int, float, int, {..}, bool)
