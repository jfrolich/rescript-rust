open Mocha
open Test_utils

module type Like = module type of Package_module_type_same_name.Held
module Same: Like = Package_module_type_same_name.Held

module type Holder = {
  module Q: Like
}
module Replaced: Holder with module Q = Package_module_type_same_name.Held = {
  module Q = Package_module_type_same_name.Held
}

describe(__MODULE__, () => {
  test("the module", () => eq(__LOC__, (Same.Named.label, Replaced.Q.Named.label), ("module", "module")))
})
