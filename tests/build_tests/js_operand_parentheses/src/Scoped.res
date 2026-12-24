// JSX is kept in this project, and JSX cannot name a member read with
// brackets: the elements are calls. OCaml writes `<Scoped["a-b"].card />`.
module React = {
  type element
  type component<'props>
  type componentLike<'props, 'return> = 'props => 'return
  external component: componentLike<'props, element> => component<'props> = "%identity"
  @val external jsx: (component<'props>, 'props) => element = "globalThis.jsx"
}

module Card = {
  type props = {title: string}
  @module("scoped-components") @scope("a-b")
  external make: React.component<props> = "card"
}
module Deep = {
  type props = {title: string}
  @module("scoped-components") @scope(("d", "a-b"))
  external make: React.component<props> = "card"
}

let card = () => <Card title="one" />
let deep = () => <Deep title="two" />
