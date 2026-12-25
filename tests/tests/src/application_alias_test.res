open Mocha
open Test_utils

module A = Application_alias
module Z = A.F(A.X)

let same: Z.A1.Y.I.c = Application_alias_second.R.A1.Y.I.c

describe(__MODULE__, () => {
  test("components of an alias inside a functor's result", () => {
    eq(__LOC__, (same.k, Application_alias_second.c, Application_alias_second.ofUnit.k), (4, 4, 4))
    eq(__LOC__, Application_alias_second.R.A1.Y.I.v == A.X.I.v, true)
    eq(
      __LOC__,
      (Application_alias_same_place.theirs.k, Application_alias_same_place.k, Application_alias_same_place.ofUnit),
      (4, 4, 4),
    )
    eq(__LOC__, Application_alias_same_place.mine.k, "reader")
  })
})
