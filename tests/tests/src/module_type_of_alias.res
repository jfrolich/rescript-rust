module Base = {
  type e = Red | Green
  type l = array<e>
  let v: l = [Red]
}

module Alias = Base
