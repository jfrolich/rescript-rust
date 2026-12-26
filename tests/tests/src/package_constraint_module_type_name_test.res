open Mocha
open Test_utils

module Holder = {
  module N = {
    type t = int
    let v = 41
  }
}

describe(__MODULE__, () => {
  test("a constraint through a module type's name", () => {
    eq(__LOC__, Package_constraint_module_type_name.increment(module(Holder)), 42)
  })
})
