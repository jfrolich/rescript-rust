// A module and a module type of one name are two items. A package names the
// second. Read by `package_module_type_same_name_test`.
module Held = {
  module Named = {
    let label = "module"
  }
  module type Named = {
    let value: int
  }
  let pack = module({let value = 1}: Named)
}
