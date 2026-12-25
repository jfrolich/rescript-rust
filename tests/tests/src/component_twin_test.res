open Mocha
open Test_utils
open Component_twin_left.Deep.Sub.Al.In

module Right = {
  module X = {
    module Deep = Component_twin_right.Deep
  }
}

// `D.E.In` is an alias of `Z.Other` by its module type, also for a module that
// is reached through an alias of `D` or an open of it.
module Z = {
  module Other = {
    let k = "other"
  }
}
module D = {
  module type S = {
    module In = Z.Other
  }
  module E: S = {
    module In = Z.Other
  }
}
module AliasOfD = D
open D
module type T = {
  let k: string
}
module M: T = E.In

describe(__MODULE__, () => {
  test("a unit reads its own modules", () => {
    eq(__LOC__, show(k), "left shows left")
    eq(
      __LOC__,
      Right.X.Deep.Sub.Al.In.show(Right.X.Deep.Sub.Al.In.k),
      "right shows right",
    )
  })
  test("a module read through an open", () => eq(__LOC__, M.k, "other"))
})
