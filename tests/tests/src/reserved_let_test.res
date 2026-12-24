open Mocha
open Test_utils

// The compiler's own variable for the constrained module is named `let`,
// which is no name in JavaScript.
module Constrained: {
  let v: string
} = Reserved_let_lib.W.D

// So is the one for a module packed with a smaller signature.
module type S = {
  let v: string
}
let packed = module(Reserved_let_lib.W.D: S)

describe(__MODULE__, () => {
  test("a constrained path", () => eq(__LOC__, Constrained.v, "value"))
  test("a packed path", () => {
    module Packed = unpack(packed)
    eq(__LOC__, Packed.v, "value")
  })
})
