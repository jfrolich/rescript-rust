open Mocha
open Test_utils

module Same: module type of Copied_signature_types = Copied_signature_types

module Read = (X: Same.T) => {
  let first = (k: X.Q.k) =>
    switch k {
    | X.Q.K([X.Q.Green(s)]) => s
    | _ => ""
    }
  let nested = (k: X.R.Al.k) =>
    switch k {
    | X.R.Al.K([X.R.Al.Green(s)]) => s
    | _ => ""
    }
  let value = (first(X.Q.K([X.Q.Green("q")])), nested(X.R.Al.v))
}

module Value = Read({
  module Q = Copied_signature_unit.Sub
  module R = Copied_signature_unit.Sub
})

describe(__MODULE__, () => {
  test("the items of a copied signature keep their own names", () =>
    eq(__LOC__, Value.value, ("q", "x"))
  )
})
