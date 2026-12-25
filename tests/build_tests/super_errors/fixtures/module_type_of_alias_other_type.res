module Base = {
  type e = Red | Green
}
module Alias = Base
module M: module type of Alias = {
  type e = Red | Green
}
