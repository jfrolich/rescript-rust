open Mocha
open Test_utils

module Far = {
  include Module_type_name_alias.M.Z.Q.W
}
module Sealed: module type of Module_type_name_alias.Other.In.W = Module_type_name_alias.Other.In.W

describe(__MODULE__, () => {
  test("in the same unit", () => eq(__LOC__, Module_type_name_alias.here, ("far", "far", "far")))
  test("from another unit", () => eq(__LOC__, (Far.v, Sealed.v), ("far", "far")))
})
