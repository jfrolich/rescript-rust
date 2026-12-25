open Mocha
open Test_utils

describe(__MODULE__, () => {
  test("a module of the same name further out", () =>
    eq(__LOC__, (Nested_same_name.A.v, Nested_same_name.same), ("p outer", "outer"))
  )
})
