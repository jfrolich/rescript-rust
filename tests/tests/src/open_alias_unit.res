module A: module type of Open_alias_source = Open_alias_source

module Nested = {
  module Y: module type of Open_alias_source = Open_alias_source
}
