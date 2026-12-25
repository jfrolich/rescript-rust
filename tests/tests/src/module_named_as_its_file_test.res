open Mocha
open Test_utils

module Alias = Module_named_as_its_file.Nested.Alias

let color: Alias.color = Alias.same(Alias.color)
let base: Module_named_as_its_file.Base.color = color
let number = switch color {
| Alias.Red => 0
| Alias.Green(n) => n
}

describe("Module_named_as_its_file", () => {
  test("the types of an alias of a module with the name of its file", () => {
    eq(__LOC__, number, 3)
    eq(__LOC__, base, Module_named_as_its_file.Base.color)
  })
})
