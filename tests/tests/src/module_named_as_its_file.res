module Base = {
  type color = Red | Green(int)
  let color = Green(3)
  let same = (x: color) => x
}

module Nested = {
  // This module has the name of its file.
  module Module_named_as_its_file = Base
  module Alias = Module_named_as_its_file
}

// `module type of` through an alias of such a module.
module Shapes = {
  module Impl = {
    type t = int
    let make = (): t => 4
  }
}

module Wrapped = {
  module Module_named_as_its_file = Shapes
  module Alias = Module_named_as_its_file
}
