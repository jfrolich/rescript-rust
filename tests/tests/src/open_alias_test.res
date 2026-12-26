open Mocha
open Test_utils

// An alias of a unit, opened: its modules are aliases of the unit's modules.
module O = Open_alias_unit
open O

module type HasV = {let v: string}
let packed = module(A.In: HasV)

module type WithNested = {module Q: module type of Nested}
module M: WithNested with module Q = Nested = {module Q = Nested}

describe(__MODULE__, () => {
  test("modules of an opened alias", () => {
    let module(P) = packed
    eq(__LOC__, P.v, "in")
    eq(__LOC__, M.Q.Y.In.v, "in")
  })
})
