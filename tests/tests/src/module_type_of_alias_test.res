// A module type taken from an alias names the types of the aliased module: a
// module of that type has the constructors of the original.
open Mocha
open Test_utils

module type S = module type of Module_type_of_alias.Alias
module M: S = Module_type_of_alias.Alias

let first: M.l = Module_type_of_alias.Alias.v

let name = switch first {
| [Module_type_of_alias.Alias.Red] => "red"
| _ => "other"
}

describe(__MODULE__, () => {
  test("the constructors are those of the original", () => eq(__LOC__, name, "red"))
})
