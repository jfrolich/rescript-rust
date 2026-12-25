open Mocha
open Test_utils

describe(__MODULE__, () => {
  test("an argument of a constrained parameter in a signature", () => {
    eq(__LOC__, Signature_constrained_argument.Applied.result, 4)
  })
})
