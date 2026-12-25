module React = {
  type element = Jsx.element
  type component<'props> = Jsx.component<'props>
  type componentLike<'props, 'return> = Jsx.componentLike<'props, 'return>
}

module Keyed = {
  @module("m") @react.component
  external make: (~a: int, ~key: string=?) => React.element = "default"
}
