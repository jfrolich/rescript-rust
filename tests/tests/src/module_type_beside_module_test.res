open Mocha
open Test_utils

module O = Module_type_beside_module_source

module type Made = module type of O.Impl.Make
module Made: Made = O.Impl.Make

let same = (x: O.Impl.Make.own): O.Around.Impl.Make.own => x
let renamed = (x: O.Renamed.Make.own): O.Renamed.Make.own => x

describe(__MODULE__, () => {
  test("a module declared with a module type beside it, through an alias of the unit", () => {
    eq(__LOC__, same(O.Impl.Make.v), O.Around.Impl.Make.v)
    eq(__LOC__, renamed(O.Renamed.Make.v), O.Renamed.Make.v)
  })
})
