// `Same` and `W` are aliases that name a sibling.
module Inner = {
  let v = 2
}
module Same = Inner
module Outer = {
  module Deep = Enclosing_name_opened_base.Same
}
module W = Outer
