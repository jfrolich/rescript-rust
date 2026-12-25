// The default action of an unboxed variant is printed in two clauses of one
// `switch`. OCaml declares its `match` twice in that scope, so the module did
// not load.
open Mocha
open Test_utils

@unboxed type value = N(int) | T(string) | B(bool) | D(Date.t) | A(array<int>)

exception IsDate

let classify = (x, y: unit => value) => {
  let r = switch x {
  | T(_) => 1
  | D(_) => throw(IsDate)
  | _ =>
    switch y() {
    | T(_) => 3
    | N(_) => 4
    | _ => 5
    }
  }
  r + 1
}

describe(__MODULE__, () => {
  test("the default action stands in two clauses", () => {
    eq(__LOC__, 2, classify(T("a"), () => N(1)))
    eq(__LOC__, 4, classify(N(1), () => T("a")))
    eq(__LOC__, 5, classify(B(true), () => N(1)))
    eq(__LOC__, 6, classify(A([]), () => A([])))
    eq(
      __LOC__,
      "date",
      switch classify(D(Date.make()), () => N(1)) {
      | _ => "none"
      | exception IsDate => "date"
      },
    )
  })
})
