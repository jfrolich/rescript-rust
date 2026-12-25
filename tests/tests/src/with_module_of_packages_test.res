open Mocha
open Test_utils

module Z: With_module_of_packages.Holder with module Q = With_module_of_packages.Held = {
  module Q = With_module_of_packages.Held
}

module Removed: With_module_of_packages.Taker with module Q := With_module_of_packages.Held = {
  let v = 2
}

module type Here = {
  module Q: module type of With_module_of_packages.Held
}
module OfHere: Here with module Q = With_module_of_packages.Held = {
  module Q = With_module_of_packages.Held
}

module Made: With_module_of_packages.Made.Holder with module Q = With_module_of_packages.Made.Q = {
  module Q = With_module_of_packages.Made.Q
}

module Below = Z.Q.Below.Read({
  module In = Z.Q.Constrained.In
})

describe(__MODULE__, () => {
  test("a package of a named module type", () => {
    module P = unpack(Z.Q.pack: Z.Q.Named)
    eq(__LOC__, P.In.read(P.In.k), 1)
  })
  test("a package below the module it is constrained in", () => {
    module P = unpack(OfHere.Q.Below.pack: OfHere.Q.Below.OfConstrained)
    eq(__LOC__, P.In.read(P.In.k), 1)
  })
  test("a functor whose parameter names it", () => eq(__LOC__, Below.value, 1))
  test("a module of a functor's result", () => {
    module P = unpack(Made.Q.pack: Made.Q.Named)
    eq(__LOC__, P.v, 3)
  })
  test("the removed module", () => eq(__LOC__, Removed.v, 2))
})
