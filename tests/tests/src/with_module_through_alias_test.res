open Mocha
open Test_utils
open With_module_through_alias

describe(__MODULE__, () => {
  test("the copies hold the module's items", () =>
    eq(
      __LOC__,
      [Z1.Q.v, Z2.Q.v, Z3.Q.v, Z5.Q.v],
      ["Lib.Other.Al", "Lib.Other.Al", "Lib.Other.Al", "Lib.Other.Al"],
    )
  )
  test("their types are those of the module", () =>
    eq(
      __LOC__,
      [
        Lib.Other.In.show(Z1.Q.Al.k),
        Z2.Q.In.show(Lib.Other.In.k),
        Z3.Q.Al.show(Z1.Q.In.k),
        Z5.Q.Al.show(Z2.Q.Al.k),
      ],
      [1, 1, 1, 1],
    )
  )
})
