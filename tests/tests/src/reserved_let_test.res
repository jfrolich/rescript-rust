open Mocha
open Test_utils

// The compiler's own variable for the constrained module is named `let`,
// which is no name in JavaScript.
module Constrained: {
  let v: string
} = Reserved_let_lib.W.D

describe(__MODULE__, () => {
  test("a constrained path", () => eq(__LOC__, Constrained.v, "value"))
})
