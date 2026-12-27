open Mocha
open Test_utils

module Alias = Private_row_module_alias.Alias

describe(__MODULE__, () => {
  test("a private row in a module behind an alias", () => {
    eq(__LOC__, Private_row_module_alias.result, true)
    eq(__LOC__, Private_row_module_alias.isSecond(Alias.Inner.First), false)
  })
})
