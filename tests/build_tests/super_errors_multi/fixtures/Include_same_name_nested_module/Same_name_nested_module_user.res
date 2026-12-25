module X = {
  include Same_name_nested_module_items.M
  include Same_name_nested_module_items.H
}
module Y: {module Js: {let inner: int}} = X
